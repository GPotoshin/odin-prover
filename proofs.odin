package main

import "core:fmt"
import "core:slice"
import "core:time"

/*
Proves a theorem: all of its checks, and what the loops do as far as that is needed. The attempts at the checks are made in queue.odin, and what is
asked there in solver.odin.
*/

// What is known about the loops. The proof begins with what the clauses say, and guesses at the rest are only worth it if that isn't enough.
What_Loops_Do :: struct {
	may_assume: bool, // or only what is known already is used
	guesses: Assumed,
	known, assumed: int, // in verifier.worlds: which candidates are established, and which ones the open ones assume about each other
	guards: [][]int, // the candidates in the path of each check
	asked: [dynamic]int,
	has_slow: bool,
}

Assumed :: enum {
	None,
	Invariants, // what follows from other clauses
	All,
	Patient, // also the ones that need more time
}

// They are tried as soon as nothing else promises that many proofs in each millisecond, for each open check: without them all of these have to be
// proved, and with every one it gets less likely that this is possible.
BEGIN_AT :: [Assumed]f32{.None = 0, .Invariants = 0.1, .All = 0.05, .Patient = 3e-4}

search_proofs :: proc(effort: Effort, work: ^time.Duration) -> []Check_State {
	if len(verifier.inductions) > 1 { // it was tried before, and only_with() has left the checks of one of them
		resize(&verifier.inductions, 1)
		for &check in verifier.checks do check.way = 0
	}
	ways := verifier.ways if len(verifier.inductions) > 0 else nil
	count, way := len(verifier.checks), 0
	if len(ways) > 1 && verifier.theorem.how.induction > 0 {
		add_inductions(ways[1:])
		way = min(verifier.theorem.how.induction, len(verifier.inductions) - 1)
	}
	states := make([]Check_State, count * max(len(ways), 1))
	if prove_as_before(states, way, work) && effort == .Quick && !verifier.theorem.is_second_try do return only_with(states, count, way)
	needed: [dynamic]int
	for check, i in verifier.checks do if check.way == way && check.candidate == 0 && .Decided not_in states[i].flags do append(&needed, i)
	q := Queue{states = states, effort = effort, work = work, needed = needed[:], may_assume = true, way = way, others = ways[min(1, len(ways)):]}
	begin_with_what_is_known(&q)
	add_first(&q, needed[:])
	run(&q)
	if verifier.is_proved_with_ideas do return states // by a rival, see run(), and then the checks are the ones of its proof
	end_with_what_is_known(&q)
	return only_with(states, count, q.way)
}

// From now on there are only the checks of one induction: the one that has worked, or else the first one, with all examples.
only_with :: proc(states: []Check_State, count, way: int) -> []Check_State {
	way := way if is_proved_with(states, way) else 0
	for i in 0..<count {
		verifier.checks[i], states[i] = verifier.checks[way * count + i], states[way * count + i]
		for j := i; j < len(verifier.checks); j += count do if states[j].example != "" do states[i] = states[j]
	}
	resize(&verifier.checks, count)
	return states[:count]
}

// Which guesses are right? For what only needs these, and nothing else
use_candidates :: proc(states: []Check_State, work: ^time.Duration) -> (has_some: bool) {
	q := Queue{states = states, effort = .Short, work = work}
	begin_with_what_is_known(&q)
	q.guesses = .All
	begin_to_assume(&q)
	run(&q)
	end_with_what_is_known(&q)
	for candidate in verifier.candidates do has_some ||= candidate.is_used
	return
}

// Which candidates are used from now on. An attempt keeps the ones that there were when it began.
note_world :: proc() -> int {
	world := make([]bool, len(verifier.candidates))
	for candidate, i in verifier.candidates do world[i] = candidate.is_used
	append(&verifier.worlds, world)
	return len(verifier.worlds) - 1
}

use_world :: proc(world: int) { for &candidate, i in verifier.candidates do candidate.is_used = verifier.worlds[world][i] }

begin_with_what_is_known :: proc(q: ^Queue) {
	q.known = note_world()
	q.assumed = q.known
}

end_with_what_is_known :: proc(q: ^Queue) {
	if verifier.has_open_candidates do use_world(q.known)
	verifier.has_open_candidates, verifier.is_patient = false, false
}

more_guesses :: proc(q: ^Queue) -> (more: Assumed, is_there: bool) {
	if !q.may_assume do return
	invariants, guesses := 0, 0
	for candidate, i in verifier.candidates do if i > 0 && !candidate.is_measure {
		if candidate.is_guess do guesses += 1
		else do invariants += 1
	}
	switch {
	case q.guesses < .Invariants && invariants > 0 && (guesses == 0 || guesses > 2 * invariants): return .Invariants, true
	case q.guesses < .All && guesses > 0: return .All, true
	case q.guesses < .Patient && q.has_slow && q.effort == .Full: return .Patient, true
	}
	return
}

// If something has no proof with what is known, or if nothing else promises much. If that is everything then the first one without a proof is a failure.
assume_more :: proc(q: ^Queue, most: f32) -> (has_begun: bool) {
	if verifier.has_open_candidates do return false
	begin_at := BEGIN_AT
	has_failure, open := false, 0
	for i in q.needed do if .Proved not_in q.states[i].flags && is_about_code(verifier.checks[i]) {
		if .Decided not_in q.states[i].flags do open += 1
		else if !verifier.is_small || q.states[i].example != "" do has_failure = true
	}
	for has_failure || open > 0 {
		more := more_guesses(q) or_break
		if !has_failure && most >= min(SOON, begin_at[more] * f32(open)) do return false
		q.guesses = more
		if begin_to_assume(q) do return true
	}
	if has_failure do fail(q)
	return false
}

// Follow the guards of a check, then the guards needed to establish those
// candidates. A loop invariant can depend on itself or another invariant.
reachable_candidates :: proc(guards: [][]int, roots: []int, checks: []Check, count: int) -> []bool {
	needed := make([]bool, count)
	mark :: proc(needed: []bool, guards: []int) -> (changed: bool) {
		for guard in guards do if !needed[guard] do needed[guard], changed = true, true
		return
	}
	for i in roots do mark(needed, guards[i])
	for changed := true; changed; {
		changed = false
		for check, i in checks do if check.candidate > 0 && needed[check.candidate] {
			if mark(needed, guards[i]) do changed = true
		}
	}
	return needed
}

// Search only for invariants that could help an open check. Standalone
// inference (use_candidates) asks about every candidate.
begin_to_assume :: proc(q: ^Queue) -> (is_new: bool) {
	if len(q.guards) != len(verifier.checks) do q.guards = guards_in_paths()
	needed: []bool
	if q.may_assume {
		roots: [dynamic]int
		for i in q.needed do if .Proved not_in q.states[i].flags && is_about_code(verifier.checks[i]) do append(&roots, i)
		needed = reachable_candidates(q.guards, roots[:], verifier.checks[:], len(verifier.candidates))
	}
	for &candidate, i in verifier.candidates {
		if i == 0 || candidate.is_measure || candidate.is_used || candidate.is_guess && q.guesses == .Invariants do continue
		if !q.may_assume || needed[i] do candidate.is_used, is_new = true, true
	}
	verifier.has_open_candidates, verifier.is_patient = is_new, q.guesses == .Patient
	clear(&q.asked)
	return
}


// When everything that was asked about the candidates has an answer: without a lost one others can be wrong too, so these are asked again.
settle_candidates :: proc(q: ^Queue) {
	if !verifier.has_open_candidates do return
	checks := verifier.checks[:]
	is_needed := !q.may_assume
	for i in q.needed do is_needed ||= .Proved not_in q.states[i].flags && is_about_code(checks[i])
	if !is_needed { // what was known before was enough
		#reverse for attempt in q.attempts do if checks[attempt.checks[0]].candidate > 0 do end_attempt(q, attempt)
		end_with_what_is_known(q)
		return
	}
	for attempt in q.attempts do if checks[attempt.checks[0]].candidate > 0 do return
	for i in q.asked do if .Proved not_in q.states[i].flags {
		verifier.candidates[checks[i].candidate].is_used = false
		q.has_slow ||= .Too_Slow in q.states[i].flags
	}
	clear(&q.asked)
	for check, i in checks do if check.candidate > 0 && verifier.candidates[check.candidate].is_used && !(.Proved in q.states[i].flags && is_still_assumed(q.guards[i], q.states[i].world)) do append(&q.asked, i)
	// What isn't true before the loop doesn't have to be tried in the loop.
	starts := slice.filter(q.asked[:], proc(position: int) -> bool { return verifier.checks[position].goal.kind == .Before_Loop })
	if len(starts) > 0 do q.asked = slice.clone_to_dynamic(starts)
	q.assumed = note_world()
	for i in q.asked do q.states[i] = {}
	add_first(q, q.asked[:])
	if len(q.asked) > 0 do return
	// Now they are proved with nothing but each other.
	verifier.has_open_candidates = false
	is_new := false
	for candidate, i in verifier.candidates do is_new ||= candidate.is_used && !verifier.worlds[q.known][i]
	if !is_new do return
	q.known = q.assumed
	open: [dynamic]int
	for i in q.needed do if .Proved not_in q.states[i].flags && is_about_code(checks[i]) {
		drop_attempts(q, i)
		q.states[i] = {work = q.states[i].work}
		append(&open, i)
	}
	add_first(q, open[:])
}

// What was assumed for a proof, of the candidates in its path. If one of these is lost then so is the proof.
is_still_assumed :: proc(guards: []int, world: int) -> bool {
	for i in guards do if verifier.worlds[world][i] && !verifier.candidates[i].is_used do return false
	return true
}

guards_in_paths :: proc() -> [][]int {
	guards: map[Term]int
	for candidate, i in verifier.candidates do if i > 0 do guards[candidate.guard] = i
	known: map[Term][]int
	found := make([][]int, len(verifier.checks))
	if len(guards) > 0 do for check, i in verifier.checks {
		if check.path not_in known {
			inside: [dynamic]int
			for part in subterms(check.path) do if part in guards do append(&inside, guards[part])
			known[check.path] = inside[:]
		}
		found[i] = known[check.path]
	}
	return found
}

// Nothing may rely on an invariant without a proof. If this ever happens then it's a mistake in here, and not in what is verified.
ensure_that_nothing_is_open :: proc(states: []Check_State) {
	ensure(!verifier.has_open_candidates, "a proof relies on invariants that aren't proved yet")
	guards := guards_in_paths()
	for check, i in verifier.checks {
		candidate := verifier.candidates[check.candidate] if check.candidate > 0 else Candidate{}
		if check.is_about_requires || check.candidate > 0 && (!candidate.is_used || candidate.is_measure) do continue
		ensure(.Proved in states[i].flags, "an invariant was used without a proof")
		ensure(is_still_assumed(guards[i], states[i].world), "a proof relies on an invariant that was lost")
	}
}

prove_checks :: proc(is_quick: bool, work: ^time.Duration) -> (proved: bool) {
	checks := verifier.checks[:]
	verifier.proof_started = time.tick_now()
	defer stop_rival()
	states := search_proofs(.Quick if is_quick else .Full, work)
	if verifier.theorem.budget_hit {
		tell(.Stopped, line_of(verifier.theorem), verifier.theorem.name, "proof search reached the %d ms work budget", options.budget)
		log_open_checks(states)
		return false
	}
	if verifier.is_proved_with_ideas do return true
	if options.record != "" && !is_quick && !is_interrupted && !is_disproved_by(verifier.runs) do record_choices(slice.clone(states), work)
	if is_interrupted {
		log_open_checks(states)
		return false
	}
	if verifier.asks_for_lemmas do return false
	proved = true
	reported: [dynamic]int
	given_up, first_given_up, first_invariant := 0, 0, -1
	for state, i in states do if checks[i].candidate == 0 {
		if checks[i].is_about_requires {
			if .Proved in state.flags {
				verifier.theorem.state = .Not_Tried
				return not_verified(line_of(verifier.theorem), "no input satisfies the requires clauses")
			}
			continue
		}
		proved &&= .Proved in state.flags
		verifier.is_blocked ||= .Proved not_in state.flags && checks[i].goal.kind != .Question
		if is_quick && state.example != "" do verifier.theorem.is_wrong = !has_unused_axioms()
		if .Proved in state.flags || is_quick || is_reported_already(states, i) do continue
		if .Gives_Up in state.flags && state.example == "" {
			if given_up == 0 do first_given_up = i
			given_up += 1
			if first_invariant < 0 && (checks[i].goal.kind == .Before_Loop || checks[i].goal.kind == .After_Round) do first_invariant = i
			continue
		}
		append(&reported, i)
	}
	if proved do ensure_that_nothing_is_open(states)
	if proved && is_disproved_by(verifier.runs) {
		tell(.Not_Proved, line_of(verifier.theorem), verifier.theorem.name, "there is a proof, but a run of the code breaks it. That is a mistake in 1prover, please report it")
		for one in verifier.runs.broken do report_run(one)
		return false
	}
	is_invariant :: proc(position: int) -> bool { kind := verifier.checks[position].goal.kind; return kind == .Before_Loop || kind == .After_Round }
	if first_invariant >= 0 && !slice.any_of_proc(reported[:], is_invariant) {
		#reverse for position, i in reported do if states[position].example == "" {
			ordered_remove(&reported, i)
			given_up += 1
		}
		inject_at(&reported, 0, first_invariant)
		given_up -= 1
	}
	if len(reported) == 0 && given_up > 0 {
		append(&reported, first_given_up)
		given_up -= 1
	}
	if proved do stop_rival()
	calls, candidates := len(verifier.theorem.calls), verifier.candidates
	if len(reported) > 0 {
		if verifier.takes_its_time do return false // nobody reads what it would say about that, and the runs belong to the original
		if !is_disproved_by(verifier.runs) do wait_for_rival(work^)
		if !is_quick && may_ask_for_ideas() && try_ideas(states, work) do return true
		report_failures(states, reported[:], given_up, work)
		given_up = 0
	}
	resize(&verifier.theorem.calls, calls)
	verifier.checks, verifier.candidates = slice.clone_to_dynamic(checks), candidates
	if options.checks do log_checks(states)
	if proved do find_endings(states, work)
	for state, i in states do if is_needed := checks[i].candidate == 0 || verifier.candidates[checks[i].candidate].is_used || verifier.candidates[checks[i].candidate].is_measure; is_needed do use_lemmas_of(state)
	if proved do prove_finite(work)
	if (proved || !is_quick) && !clauses_are_defined(states, work, !proved) do return false
	if proved && verifier.asks_about_nan && verifier.theorem.has_floats {
		tell(.Not_Proved, line_of(verifier.theorem), verifier.theorem.name, "it asks about NaN or infinity. With numbers that isn't known, and with the bits it isn't proved")
		return false
	}
	if proved || verifier.theorem.is_about_axioms do verifier.theorem.how = how_it_was_proved(states)
	if options.invariants && !options.fewer_invariants && proved do for candidate, i in verifier.candidates do if i > 0 && candidate.is_used && !candidate.is_measure {
		tell(.Found, candidate.line, verifier.theorem.name, "invariant %s", text_to_copy(candidate))
	}
	if options.fewer_invariants && proved do for i in needed_to_read(states, work) {
		tell(.Found, verifier.candidates[i].line, verifier.theorem.name, "invariant %s", text_to_copy(verifier.candidates[i]))
	}
	return
}

MILLISECONDS_FOR_FEWER :: 5000

// Two invariants often say nearly the same, and then a proof takes some of both. So it is tried without a part of them, and that gets smaller.
needed_to_read :: proc(states: []Check_State, work: ^time.Duration) -> []int {
	is_needed := needed_candidates(work)
	kept: [dynamic]int
	for candidate, i in verifier.candidates do if i > 0 && candidate.is_used && !candidate.is_measure && is_needed[i] do append(&kept, i)
	start := time.tick_now()
	for size := max(len(kept) / 3, 1); size > 0; size /= 2 {
		for at := 0; at < len(kept) && time.tick_since(start) < MILLISECONDS_FOR_FEWER * time.Millisecond; {
			fewer := slice.concatenate([][]int{kept[:at], kept[min(at + size, len(kept)):]})
			if is_proved_without_others(fewer, work) do kept = slice.to_dynamic(fewer)
			else do at += size
		}
	}
	return kept[:]
}

is_proved_without_others :: proc(kept: []int, work: ^time.Duration) -> bool {
	before := slice.clone(verifier.candidates[:])
	defer copy(verifier.candidates[:], before)
	for &candidate, i in verifier.candidates do if !candidate.is_measure do candidate.is_used = slice.contains(kept, i)
	positions: [dynamic]int
	for check, i in verifier.checks do if !check.is_about_requires && (check.candidate == 0 || verifier.candidates[check.candidate].is_used) do append(&positions, i)
	states := make([]Check_State, len(verifier.checks))
	attempts, _ := attempts_as_before(states, positions[:])
	decide(states, positions[:], .As_Before, work, attempts)
	for i in positions do if .Proved not_in states[i].flags do return false
	return true
}

log_open_checks :: proc(states: []Check_State) {
	told: [dynamic]Check
	more := 0
	for check, i in verifier.checks do if check.candidate == 0 && !check.is_about_requires && .Proved not_in states[i].flags && !is_reported_already(states, i) {
		is_told := len(told) == 3
		for other in told do is_told ||= other.line == check.line && is_same_goal(other.goal, check.goal)
		if is_told {
			more += 1
			continue
		}
		append(&told, check)
		tell(.Stopped, check.line, verifier.theorem.name, "neither proved nor refuted so far: %s", success_of(check.goal)).goal = check.goal
		log_what_is_shared(check)
	}
	if more > 0 do detail("and %d more like that", more)
}

log_checks :: proc(states: []Check_State) {
	for check, i in verifier.checks do if .Proved in states[i].flags && !check.is_about_requires {
		if check.candidate > 0 && !verifier.candidates[check.candidate].is_used do continue
		how := "without Z3" if states[i].time == 0 else fmt.tprintf("%v%s", states[i].strategy, fmt.tprintf(" with %d others", states[i].asked_with) if states[i].asked_with > 0 else "")
		log_line("  %8s  %s  %s: %s", show_time(states[i].time), place(check.line), how, success_of(goal_of(check)))
	}
}

// With the words of a guess that a person can read
goal_of :: proc(check: Check) -> (goal: Goal) {
	goal = check.goal
	if check.candidate > 0 {
		goal.clause = fmt.tprintf("invariant %s", readable(verifier.candidates[check.candidate].text))
		if goal.kind == .Smaller || goal.kind == .No_Larger do goal.whose = "a call or an iteration"
	}
	return
}

is_reported_already :: proc(states: []Check_State, position: int) -> bool {
	check := verifier.checks[position]
	if check.candidate == 0 do for other, i in verifier.checks[:position] {
		if .Decided in states[i].flags && .Proved not_in states[i].flags && !other.is_about_requires && other.candidate == 0 && other.way == check.way && other.line == check.line && is_same_goal(other.goal, check.goal) do return true
	}
	return false
}
