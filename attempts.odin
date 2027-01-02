package main

import "core:fmt"
import "core:reflect"
import "core:mem"
import "core:slice"
import "core:strings"
import "core:time"

/*
What can be tried for a check, and what an answer means. When each of these attempts has its turn is decided in queue.odin.
*/

Attempt :: struct {
	checks: []int,
	strategy: Strategy,
	variant: int,
	seed: u32,
	is_strict: bool,
	is_lean: bool, // only the smaller question, see can_be_lean()
	is_first: bool,
	is_known: bool, // it has worked the last time
	lemmas: string,
	without: Detours,
	milliseconds: u32, // for each question, or 0 if it pauses instead
	fixed: f32, // then this is what it promises
	kind: int, // see kind_of_attempt()
	rates: Rates,
	least: f32,
	most: u32, // milliseconds in all
	world: int, // what it assumes about the loops, see proofs.odin
	again: int, // how often Z3 has given up before, see ask_again()

	state: enum u8 {Waiting, Running, Paused},
	spent, until, began_at: u32, // milliseconds. If it isn't paused then the ones that it had are gone, but it isn't worth it to try it with fewer
	process: Process,
	pipe, control: Pipe,
	received: [dynamic]byte,
	started: time.Tick,
	work, last_work: time.Duration, // in all, and since it was started or went on
	token: ^Tokens,
	has_twin, has_crashed: bool,
}

Detours :: bit_set[enum u8 {
	Together,
	Lean,
	Candidates, // it was proved without any of them, or without the guesses
	Guesses,
}; u8]

// What comes through the pipe: one of these for every check, and then the names of lemmas, an example or a core
Answer :: struct #packed {
	kind: byte,
	question: Fingerprint, // of the proof, or what was asked first if there is none and that is worth to be remembered
	lean: Lean_Question,
}

Lean_Question :: enum u8 { None, Too_Slow, Gave_Up }

write_answer :: proc(attempt: Attempt, kind: byte) {
	never_pause_again()
	answer := Answer{kind, last_proved if kind >= PROVED else first_question, lean_question}
	write_all(attempt.pipe, mem.ptr_to_bytes(&answer))
}

answer_for :: proc(attempt: Attempt, i: int) -> (answer: Answer, is_there: bool) {
	if i < 0 || i >= len(attempt.received) / size_of(Answer) do return {kind = UNKNOWN}, false
	mem.copy(&answer, &attempt.received[i * size_of(Answer)], size_of(Answer))
	return answer, true
}

after_answers :: proc(attempt: Attempt) -> []byte {
	// Check the count before converting it to a byte offset.
	if len(attempt.checks) > len(attempt.received) / size_of(Answer) do return attempt.received[len(attempt.received):]
	return attempt.received[len(attempt.checks) * size_of(Answer):]
}

PROVED :: 0x80
HAS_EXAMPLE :: 'e'
UNKNOWN :: 'u'
GAVE_UP :: 'g'
LEAN_GAVE_UP :: 'l'
PAUSED :: 'p'

FIRST_MILLISECONDS :: 60
QUICK_MILLISECONDS :: 40
QUICK_TRIES :: 3
REMEMBERED_TRIES :: 2
SHORT_MILLISECONDS :: 700
LONG_MILLISECONDS :: 3000

Check_Flag :: enum u8 {
	Decided, // nothing else is tried
	Proved,
	Gives_Up, // because another one has no proof
	Too_Slow,
	Was_Asked,
	Small,
	Can_Be_Lean,
	Lean_Gave_Up,
}

Check_State :: struct {
	flags: bit_set[Check_Flag; u16],
	using proof: Found_Proof,
	world: int, // what the proof assumes about the loops
	asked_with: int, // so many other checks were in the same question, so its time is theirs too
	outlook: ^Outlook,
	failed: bit_set[Strategy],
	work, time: time.Duration, // in all, and of the attempt with the proof
	example: string,
	core: []byte, // which candidates the proof needs, see needed_candidates
}

has_unused_axioms :: proc() -> bool {
	if !verifier.theorem.in_clauses && !verifier.theorem.is_about_axioms do for axiom in verifier.axioms do if !is_about_procedures(axiom) && !slice.contains(verifier.theorem.relies_on[:], axiom) do return true
	return false
}

// Nobody can guess for which procedure it is needed. So such an axiom is only known to who uses it.
is_about_procedures :: proc(axiom: ^Pred) -> bool { for type in axiom.types do if type.is_procedure do return true; return false }

take_answers :: proc(q: ^Queue, attempt: ^Attempt) {
	for position, i in attempt.checks {
		state, check := &q.states[position], verifier.checks[position]
		if .Decided in state.flags do continue
		received, _ := answer_for(attempt^, i)
		note_lean(state, received)
		if received.kind < PROVED && received.question != {} do append(&answers_now, received)
		switch received.kind {
		case PROVED..=max(byte):
			state.flags += {.Decided, .Proved}
			state.world, state.time, state.asked_with = attempt.world, attempt.work, len(attempt.checks) - 1
			strategy_counts[attempt.strategy].proved += 1
			if state.failed - {attempt.strategy} != {} do strategy_counts[attempt.strategy].alone += 1
			if !attempt.is_first && attempt.milliseconds == 0 do has_worked[attempt.kind] += 1
			milliseconds := attempt.milliseconds if attempt.milliseconds > 0 else 2 * max(u32(attempt.work / time.Millisecond), FIRST_MILLISECONDS) // the next time it can take longer
			state.proof = {strategy = attempt.strategy, variant = attempt.variant, seed = attempt.seed, milliseconds = milliseconds, is_strict = attempt.is_strict, question = received.question}
			state.detours = attempt.without + what_isnt_assumed(attempt.world) + transmute(Detours)(received.kind & 0x7f)
			if received.question != {} do proved_questions[received.question] = true
			if verifier.wants_cores do state.core = slice.clone(after_answers(attempt^))
			else if attempt.strategy == .Unfold_With_Lemmas || attempt.strategy == .Products && len(attempt.checks) == 1 do state.lemmas = string(after_answers(attempt^))
			if !check.is_about_requires do note_time(&verifier.slowest_check, {time = state.work, name = verifier.theorem.name, place = strings.clone(place(check.line)), what = strings.clone(success_of(goal_of(check)))})
			drop_attempts(q, position)
			if len(verifier.inductions) > 1 && q.effort != .As_Before && is_proved_with(q.states, check.way) {
				q.way, q.needed = check.way, checks_with(check.way)
				for way in 0..<len(verifier.inductions) do if way != check.way do end_induction(q, way)
			}
			continue
		case HAS_EXAMPLE:
			// A requires check needs only the validated satisfiability
			// result. Ordinary failures still need their own printed model.
			if len(attempt.checks) > 1 && check.candidate == 0 && !check.is_about_requires || without_examples do break
			if len(attempt.checks) == 1 do state.example = string(after_answers(attempt^))
			// It may not know about axioms that nobody has mentioned, or what is_permutation means, or that there is no more in a recursive set
			// than there has to be. So there could still be a proof.
			knows_facts := !verifier.has_sets && (len(verifier.facts) == 0 || attempt.strategy == .Recursive_With_Facts || attempt.strategy == .Examples_With_Facts)
			if !has_unused_axioms() && knows_facts || check.is_about_requires || check.candidate > 0 || verifier.is_small {
				give_up(q, position)
				continue
			}
		case UNKNOWN: state.flags += {.Too_Slow}
		}
		state.failed += {attempt.strategy}
		if received.kind == GAVE_UP do ask_again(q, attempt, position)
		if !attempt.is_first do didnt_work(q, attempt, position)
		else if q.effort == .As_Before do give_up_if_hopeless(q, position)
		else do add_others(q, position)
	}
}

what_isnt_assumed :: proc(world: int) -> Detours {
	has_some, has_guess := false, false
	for candidate, i in verifier.candidates do if verifier.worlds[world][i] {
		has_some = true
		has_guess ||= candidate.is_guess
	}
	return {.Candidates} if !has_some else {.Guesses} if !has_guess else {}
}

note_lean :: proc(state: ^Check_State, answer: Answer) {
	if answer.lean != .None do state.flags += {.Can_Be_Lean}
	if answer.lean == .Gave_Up do state.flags += {.Lean_Gave_Up}
}

// After the first attempt
add_others :: proc(q: ^Queue, position: int) {
	try_other_inductions(q)
	state, check := &q.states[position], verifier.checks[position]
	others := attempts_for(position, state^)
	if is_reported_already(q.states, position) || len(others) == 0 {
		give_up(q, position)
		return
	}
	for attempt in others do if attempt.milliseconds == 0 && state.outlook == nil do state.outlook = outlook_for(check)
	for attempt in others {
		attempt := attempt
		if attempt.milliseconds == 0 do attempt.rates = rates_of(state.outlook, &attempt)
		add_attempt(q, attempt)
	}
	give_up_if_hopeless(q, position)
}

/*
Everything that can prove it after the first attempt couldn't. Another try with the same strategy seldom helps, only that Z3 often finds in a second
with the formula as it is what it doesn't find with one that is easier to read. Whether it is worth it, and when, is up to the queue.
*/
attempts_for :: proc(position: int, state: Check_State) -> []Attempt {
	Search :: struct {
		all: [dynamic]Attempt,
		state: Check_State,
		first: Strategy,
		usual: Attempt,
	}
	add :: proc(s: ^Search, strategy: Strategy, variant := 0, seed: u32 = 0, is_strict := false) {
		attempt := s.usual
		attempt.strategy, attempt.variant, attempt.seed, attempt.is_strict = strategy, variant, seed, is_strict
		if strategy == .Products && attempt.milliseconds > 0 do attempt.milliseconds = max(attempt.milliseconds, 200)
		if strategy == .Small_Examples do attempt.milliseconds, attempt.fixed = 200, 1e-3 // it never proves anything, but it is quick, and often the first one that finds an example
		if attempt.milliseconds == 0 do attempt.without += {.Lean} // each of them asks one question
		attempt.kind = kind_of_attempt(attempt, s.first)
		append(&s.all, attempt)
		if attempt.milliseconds > 0 || .Can_Be_Lean not_in s.state.flags || seed != 0 || strategy == .Products && !verifier.has_reals || strategy == s.first && .Lean_Gave_Up in s.state.flags do return
		attempt.is_lean, attempt.without = true, {}
		attempt.kind = kind_of_attempt(attempt, s.first)
		append(&s.all, attempt)
	}
	check, theorem := verifier.checks[position], verifier.theorem
	candidate := verifier.candidates[check.candidate] if check.candidate > 0 else Candidate{}
	is_guess := check.candidate > 0 && !candidate.is_answer && !verifier.is_patient
	strategies := strategies_for(check)
	s := Search{state = state, first = strategies[0], usual = {checks = slice.clone([]int{position}), most = LONG_MILLISECONDS}}
	switch {
	case check.is_about_requires: s.usual.milliseconds, s.usual.fixed = 30, 1e-3
	case is_guess: s.usual.milliseconds, s.usual.fixed = 150 if candidate.is_measure else 50 if candidate.is_guess else 100, SOON
	case check.candidate > 0: s.usual.most, s.usual.least = 1000, FOR_GUESSES
	case theorem.is_discovered: s.usual.most = 500
	}
	has_one_less := induction_of(check).one_less != nil
	for strategy in strategies {
		// Most guesses are wrong, so what seldom finds a proof for the right ones isn't worth it. And in a small world only examples are.
		if verifier.is_small && strategy in UNFOLDS || is_guess && strategy != .Products && strategy != .Recursive_With_Facts || check.candidate > 0 && strategy == .Everything && !verifier.has_sums && len(strategies) > 1 do continue
		#partial switch strategy {
		case .Products:
			if has_automatic_lemmas() do add(&s, strategy, WITH_LEMMAS) // and what an induction says
			if induction_of(check).by == nil || has_one_less do add(&s, strategy)
			continue
		case .Smallest_Example: if len(smaller_values(check, true)) > 0 do add(&s, strategy, 1)
		}
		add(&s, strategy)
		if strategy == s.first && strategy != .Small_Examples do add(&s, strategy, seed = 3)
	}
	if !is_guess && !verifier.is_small && !check.is_about_requires && has_automatic_lemmas() && .Unfold_With_Lemmas not_in strategies_off {
		for variant in 0..=(WITH_ONE_LESS if has_one_less else WITH_LEMMAS) do add(&s, .Unfold_With_Lemmas, variant)
	}
	if len(verifier.loose_foralls) > 0 && !verifier.is_small && !check.is_about_requires && (!is_guess || .Too_Slow in state.flags) {
		if is_guess do s.usual.milliseconds = 200
		add(&s, s.first, seed = 3, is_strict = true)
	}
	if check.candidate == 0 && !check.is_about_requires && len(verifier.facts) > 0 && !without_examples {
		example := s.usual
		example.strategy, example.milliseconds, example.fixed = .Examples_With_Facts, 1000, 1e-4
		append(&s.all, example)
	}
	// What has worked before was only unlucky this time, most likely.
	if step, is_there := remembered_step(check); is_there do for i in u32(0)..<REMEMBERED_TRIES {
		append(&s.all, Attempt{checks = s.usual.checks, strategy = step.strategy, variant = int(step.variant), is_strict = step.is_strict, milliseconds = max(200, 2 * u32(step.milliseconds)), fixed = SOON, seed = u32(step.seed) + 20 + i, without = step.without})
	}
	return s.all[:]
}

// The variants of an attempt with lemmas. The first one only uses them for the terms that are there, and for the last one all that an induction says is
// about n - 1, because what it says about everything smaller can keep Z3 busy forever together with the lemmas.
WITH_LEMMAS :: 1
WITH_ONE_LESS :: 2

FOR_GUESSES :: 5e-4 // what an attempt at a guess has to promise at least, because many of them are wrong

strategies_for :: proc(check: Check) -> []Strategy {
	strategies: [dynamic]Strategy
	is_recursive := uses_recursive_functions()
	has_facts := len(verifier.facts) > 0
	has_quantifier := induction_of(check).by != nil || contains_quantifier(check.path) || contains_quantifier(check.condition)
	if !check.has_facts {
		if is_recursive do append(&strategies, Strategy.Unfold)
		if induction := induction_of(check); is_recursive && induction.open != induction.closed do append(&strategies, Strategy.Unfold_Hypothesis)
		if is_recursive && verifier.theorem.lemma == nil && check.candidate == 0 && !check.is_about_requires && !verifier.is_small && len(smaller_values(check, false)) > 0 do append(&strategies, Strategy.Smallest_Example)
		if is_recursive || has_quantifier do append(&strategies, Strategy.Recursive)
	}
	if has_facts do append(&strategies, Strategy.Recursive_With_Facts)
	// With recursive functions and a forall it would hardly ever find an example, and not always stop.
	if !check.has_facts && !check.is_about_requires && !(is_recursive && (verifier.has_quantified || has_quantifier)) do append(&strategies, Strategy.Everything)
	if verifier.theorem.is_about_axioms && !slice.contains(strategies[:], Strategy.Everything) do append(&strategies, Strategy.Everything)
	if len(strategies) == 0 do append(&strategies, Strategy.Recursive)
	// An invariant that nobody wrote is one about products only if there is one in it.
	may_have_products := !verifier.has_bits && (check.candidate == 0 || verifier.candidates[check.candidate].has_product)
	if may_have_products && (has_product(check.path) || has_product(check.condition) || definitions_have_product()) {
		if !check.has_facts && !is_recursive && verifier.has_reals do inject_at(&strategies, 0, Strategy.Unfold)
		inject_at(&strategies, min(1, len(strategies)), Strategy.Products)
	}
	if is_recursive && !check.is_about_requires && can_be_small() do inject_at(&strategies, 1, Strategy.Small_Examples)
	#reverse for strategy, i in strategies do if strategy in strategies_off && len(strategies) > 1 do ordered_remove(&strategies, i)
	return strategies[:]
}

definitions_have_product :: proc() -> bool { for definition in verifier.definitions_of_preds do if has_product(body_of(definition)) do return true; return false }

// For each question
time_for :: proc(attempt: Attempt) -> u32 {
	return clamp(5 * attempt.milliseconds, attempt.milliseconds, max(LONG_MILLISECONDS, attempt.milliseconds)) if attempt.is_known else attempt.milliseconds
}

answer_of :: proc(attempt: Attempt, check: int) -> string {
	if received, is_there := answer_for(attempt, check); is_there && attempt.state != .Paused do switch received.kind {
	case PROVED..=max(byte): return "proved"
	case HAS_EXAMPLE: return "example so far" // only what it can reach through the lemmas it was told about
	case GAVE_UP: return "gave up"
	case UNKNOWN: return "no answer"
	case LEAN_GAVE_UP: return "needs more"
	}
	return "crashed" if attempt.has_crashed else "paused" if attempt.state == .Paused else "stopped"
}

log_attempt :: proc(attempt: Attempt) {
	if events_file != nil {
		checks := make([]Event_Check, len(attempt.checks))
		kinds := reflect.enum_field_names(Goal_Kind)
		for &one, i in checks {
			check := verifier.checks[attempt.checks[i]]
			one = {attempt.checks[i], line_in_file(check.line), "Guess" if check.candidate > 0 else kinds[int(check.goal.kind)], answer_of(attempt, i)}
		}
		add_event({phase = "attempt", strategy = fmt.tprint(attempt.strategy), checks = checks, outcome = checks[0].outcome if len(checks) == 1 else "several"}, attempt.last_work)
	}
	if !options.attempts do return
	log("  %s, %v of %d ms: %v,", verifier.theorem.name, show_time(attempt.last_work), attempt.milliseconds if attempt.milliseconds > 0 else attempt.until, attempt.strategy)
	if attempt.seed != 0 do log(" with other random numbers,")
	if attempt.is_strict do log(" with strict patterns,")
	if len(attempt.checks) > 1 && verifier.checks[attempt.checks[0]].candidate > 0 do log(" guesses,")
	if attempt.is_lean do log(" lean,")
	if attempt.variant != 0 do log(" variant %d,", attempt.variant)
	if way := verifier.checks[attempt.checks[0]].way; way > 0 do log(" induction %d,", way + 1)
	for position, i in attempt.checks {
		log(" %d %s", position, answer_of(attempt, i))
		if len(attempt.checks) == 1 {
			// What follows names the obligation this attempt was working on. It is not a verdict: 'stopped' and 'paused'
			// mean the attempt ran out of its budget, and the same numbered check is often proved a moment later by
			// another attempt. Only explain.odin's "maybe %s" is a claim, and only when nothing proved it. Without the
			// word 'obligation' the line reads as 'the return breaks …', which is what a reader reports as a bug.
			check := verifier.checks[position]
			if check.candidate > 0 do log(", obligation: the invariant that %s", verifier.candidates[check.candidate].text)
			else do log(", obligation")
			log(", %s, %s", place(check.line), failure_of(check.goal))
		}
	}
	log_line("")
}
