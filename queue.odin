package main

import "core:mem"
import "core:slice"
import "core:time"

/*
A check is true if Z3 can't satisfy path && !condition. There are many ways to ask that, and nobody knows before which one works and how long that
takes. So everything that is worth a try is in one queue, and what comes next is always what promises the most proofs in each millisecond.
An attempt that isn't over by then pauses and is put back: it goes on from where it was as soon as nothing else promises more.

By then more is known, and that changes what each of them promises. What has proved another check of this theorem is likely to help here too, and what
didn't work here says which of the recorded checks this one isn't like, see choices.odin. In between other invariants can be established, and
a run of the code can show that a check is wrong. What promises too little isn't tried at all.
*/

Queue :: struct {
	states: []Check_State,
	attempts: [dynamic]^Attempt, // all that aren't over
	effort: Effort,
	work: ^time.Duration,
	needed: []int, // the checks that have to be proved
	way: int, // the induction of these, if it is a lemma
	others: []^Ast_Node, // that it could be proved with too, see try_other_inductions()
	lost: bit_set[0..<MOST_INDUCTIONS],
	using loops: What_Loops_Do, // see proofs.odin
	has_failed: bool, // one of these has no proof
	running, paused: int,
}

Effort :: enum {
	Full,
	Short, // nothing that seldom helps
	Quick, // the same, and the first failure ends it
	Note, // the first failure ends it too, and it is only about a note to a proof that is already there, see finite.odin
	As_Before, // only what is in the queue at the beginning
}

// What promises less isn't worth it. Of all proofs that were recorded one of a hundred promised less than 2e-4 at the end.
LEAST :: [Effort]f32{.Full = 3e-5, .Short = 3e-4, .Quick = 3e-4, .Note = 2.5e-3, .As_Before = 0}
LAST :: 3.1e-5 // only better than nothing
FOR_IDEAS :: 3e-4 // then others may help more, see ideas.odin
FOR_UNSAID :: 2e-3 // what a recursion needs besides its own clauses is found quickly or not at all, see unsaid.odin
FOR_ONE_OF_MANY :: 5e-3 // a lemma that is still alone, but could be proved together with others
AT_ONCE :: 1 // the first attempts of all, with a few checks together
SOON :: 0.5
WITH_OTHERS :: 2e-3 // the first attempts with another induction. Most of the time it isn't needed
SHARE_OF_OTHERS :: 0.3 // of what the same attempt would promise with the first one
MOST_PAUSED :: 10 // each of them is a process with its own memory
MILLISECONDS_BEFORE_RUNS :: 1000 // of work. An odin build is only worth it if the proof isn't there soon
MILLISECONDS_BEFORE_EXAMPLES :: 1000
SLOW_MILLISECONDS :: 250
CHECKS_AT_ONCE :: 8

decide :: proc(states: []Check_State, positions: []int, effort: Effort, work: ^time.Duration, prepared: []Attempt = nil) {
	q := Queue{states = states, effort = effort, work = work, needed = positions}
	begin_with_what_is_known(&q)
	decide_at_once(&q, positions)
	for attempt in prepared do if len(attempt.checks) > 1 || .Decided not_in states[attempt.checks[0]].flags do add_attempt(&q, attempt)
	if effort != .As_Before do add_first(&q, positions)
	run(&q)
}

run :: proc(q: ^Queue) {
	helper := &verifier.helper
	defer end_all(q) // only after an interrupt, or if the rest isn't needed anymore
	main: for !is_interrupted {
		// A paused attempt is individually bounded, but a theorem can have
		// hundreds of checks, each with several strategies and restarts.
		// Count running attempts too, excluding time waiting for a token.
		if q.effort == .Full && options.budget != 0 && !verifier.is_small && is_any_open(q) && !is_disproved_by(verifier.runs) {
			spent := q.work^
			for attempt in q.attempts do if attempt.state == .Running do spent += time.tick_since(attempt.started)
			if spent >= time.Duration(options.budget) * time.Millisecond {
				verifier.theorem.budget_hit = true
				return
			}
		}
		settle_candidates(q)
		needs_runs := verifier.asks_for_ideas && !verifier.theorem.needs[verifier.theorem]
		if needs_runs do start_runs(verifier.theorem)
		if verifier.asks_for_ideas && (!needs_runs || is_known(verifier.runs)) && start_rival(q.work^) {
			clear(&q.attempts) // they belong to the original
			if !try_ideas(q.states, q.work) do end_now()
			win(q.work)
			return
		}
		for {
			attempt, most := most_promising(q)
			if assume_more(q, most) do continue main
			if q.has_failed && (q.effort == .Quick || q.effort == .Note) || is_disproved_by(verifier.runs) do return
			if most < (FOR_UNSAID if verifier.theorem.needs[verifier.theorem] else FOR_IDEAS) && q.effort == .Full && is_any_open(q) && !q.has_failed && options.record == "" && may_ask_for_ideas() do verifier.asks_for_ideas = true
			if attempt == nil do break
			// assume_more() above can end this very attempt: fail(), give_up(), drop_attempts(), end_attempt(). It is then
			// out of q.attempts, so nothing will ever collect its result: start() would count it as running for ever, and the
			// token it takes would never come back, which stops every other worker too.
			if _, is_still_there := slice.linear_search(q.attempts[:], attempt); !is_still_there do continue
			if q.effort == .Full && !attempt.is_first && !q.has_failed && is_about_code(verifier.checks[attempt.checks[0]]) && look_for_lemmas() do return
			token := take_token(q.running == 0)
			if token == nil do break
			start(q, attempt, token)
		}
		if verifier.has_open_candidates && q.running == 0 do continue
		if _, is_more := more_guesses(q); !is_more && q.effort == .Full && helper.to != 0 && len(helper.asked) == 0 && !verifier.has_open_candidates do ask_helper(q.states, q.needed, q.running == 0)
		if q.running == 0 {
			// The helper only supplies examples for unproved checks.
			waiting := false
			for i in helper.asked do waiting ||= .Proved not_in q.states[i].flags
			if !waiting {
				helper.asked = nil
				break
			}
		}
		// Compiling a large package speculatively can cost more than the
		// proof. Failures and requests for examples still run the package.
		speculate := q.effort != .Note && len(verifier.file.src) < 128 * 1024 && q.work^ > MILLISECONDS_BEFORE_RUNS * time.Millisecond
		if helper.to != 0 && (q.has_failed && q.effort == .Full || speculate) do start_runs(verifier.theorem)
		listen(q)
	}
}

// Until something has happened
listen :: proc(q: ^Queue) {
	helper := &verifier.helper
	running := make([dynamic]^Attempt, context.temp_allocator)
	pipes := make([dynamic]Pipe, context.temp_allocator)
	append(&pipes, helper.from if len(helper.asked) > 0 else NO_PIPE)
	append(&pipes, verifier.runs_job.pipe if verifier.runs_job.process != 0 else NO_PIPE)
	append(&pipes, verifier.rival.from if verifier.rival.is_there else NO_PIPE)
	for attempt in q.attempts do if attempt.state == .Running {
		append(&running, attempt)
		append(&pipes, attempt.pipe)
	}
	next, _ := most_promising(q)
	is_ready := wait_for(pipes[:], 50 if HAS_TIMERS else 5, &tokens if next != nil else nil)
	if is_ready[2] && hear_rival() {
		end_all(q)
		give_way(q.work^)
	}
	if is_ready[1] && take_runs() {
		add_event({phase = "runs", outcome = "broken" if len(verifier.runs.broken) > 0 else "nothing broken"}, verifier.runs.time)
		if options.attempts do log_line("  %s, %v: %d runs, %d clauses are broken", verifier.theorem.name, show_time(verifier.runs.time), verifier.runs.runs, len(verifier.runs.broken))
		for i in q.needed do if .Proved not_in q.states[i].flags && is_broken_in(verifier.runs, verifier.checks[i]) {
			give_up(q, i)
			fail(q)
		}
		if is_disproved_by(verifier.runs) {
			helper.asked = nil
			return
		}
	}
	if is_orphan() {
		end_all(q)
		end_now(1)
	}
	for attempt, i in running do if attempt.state == .Running { // it can end together with another one
		if is_ready[3+i] {
			is_open := read_more(attempt.pipe, &attempt.received)
			if len(attempt.received) == 1 && attempt.received[0] == PAUSED do pause(q, attempt)
			else if !is_open do finish(q, attempt)
			continue
		}
		// The processes have their own limits. This is for a computer that is very busy, and for a system without timers.
		elapsed := time.tick_since(attempt.started)
		limit := time.Duration(len(attempt.checks) * int(time_for(attempt^) if attempt.milliseconds > 0 else attempt.until - attempt.began_at)) * time.Millisecond
		if elapsed > (10 * limit + time.Second when HAS_TIMERS else limit) {
			if attempt.milliseconds > 0 do finish(q, attempt)
			else do pause(q, attempt, is_gone = true)
		} else if q.effort == .As_Before && len(attempt.checks) == 1 && !attempt.has_twin && elapsed > SLOW_MILLISECONDS * time.Millisecond {
			attempt.has_twin = true
			twin := attempt^
			twin.received, twin.work, twin.state, twin.seed = {}, 0, .Waiting, attempt.seed + 10
			append(&q.attempts, new_clone(twin))
		}
	}
	if is_ready[0] && take_examples(q.states, q.work) { // it may be gone after this
		for i in q.needed do if .Small in q.states[i].flags do give_up(q, i)
		fail(q)
	}
	if len(helper.asked) > 0 && time.tick_since(helper.asked_at) > 2 * LONG_MILLISECONDS * time.Millisecond do helper^ = {}
}

add_attempt :: proc(q: ^Queue, attempt: Attempt) {
	attempt := attempt
	attempt.world = q.assumed if verifier.checks[attempt.checks[0]].candidate > 0 else q.known
	append(&q.attempts, new_clone(attempt))
}

// Nobody has to ask Z3 for these.
decide_at_once :: proc(q: ^Queue, positions: []int) {
	for i in positions do if state, check := &q.states[i], verifier.checks[i]; .Decided not_in state.flags {
		if check.condition == true_formula || check.path == false_formula || follows_by_conjunction(check.path, check.condition) do state.flags, state.world = {.Decided, .Proved}, len(verifier.worlds) - 1
		else if check.condition == false_formula && check.candidate > 0 do state.flags += {.Decided}
	}
}

// For the first strategy a few checks are asked together, because most of them are proved then.
add_first :: proc(q: ^Queue, positions: []int) {
	decide_at_once(q, positions)
	// Choosing a strategy walks the formula. Classify each check once,
	// then preserve the previous strategy order and order within a batch.
	groups: [Strategy][dynamic]int
	for i in positions do if .Decided not_in q.states[i].flags {
		first := strategies_for(verifier.checks[i])[0]
		append(&groups[first], i)
	}
	for first in Strategy {
		group := groups[first][:]
		for len(group) > 0 {
			n := min(CHECKS_AT_ONCE, len(group))
			add_attempt(q, Attempt{checks = group[:n], strategy = first, milliseconds = FIRST_MILLISECONDS, is_first = true, fixed = AT_ONCE})
			group = group[n:]
		}
	}
}

// Whoever has written down the steps of a proof seldom needs a lemma that isn't among them. And the more there are, the longer it takes to look at them.
later_with_lemmas :: proc() -> f32 {
	MANY :: 10
	if verifier.later == 0 {
		count := 0
		for lemma in verifier.lemma_theorems do count += int(may_find(verifier.theorem, lemma))
		verifier.later = max(f32(count) / MANY, 1)
		for clause in clauses_of(verifier.theorem) do if clause.type == .Use || verifier.theorem.lemma != nil && clause.type == .Assert {
			verifier.later *= 4
			break
		}
	}
	return verifier.later
}

// The next attempt, and what the best one promises, also of those that are already running
most_promising :: proc(q: ^Queue) -> (next: ^Attempt, most: f32) {
	best: f32
	later := later_with_lemmas()
	for attempt in q.attempts {
		rate, until := promise_of(q, attempt)
		if attempt.state != .Running && rate < least_for(q, attempt) do continue
		if attempt.strategy == .Unfold_With_Lemmas || attempt.strategy == .Products && attempt.variant != 0 do rate /= later
		most = max(most, rate)
		if attempt.state == .Running || next != nil && rate <= best do continue
		next, best = attempt, rate
		attempt.until = until
	}
	return
}

start :: proc(q: ^Queue, attempt: ^Attempt, token: ^Tokens) {
	attempt.token, attempt.started = token, time.tick_now()
	q.running += 1
	if attempt.state == .Paused {
		attempt.began_at = attempt.spent
		more := attempt.until - attempt.spent
		write_all(attempt.control, mem.ptr_to_bytes(&more))
		q.paused -= 1
	} else {
		attempt.began_at = 0
		strategy_counts[attempt.strategy].tried += 1
		control: Pipe
		if attempt.milliseconds == 0 do control, attempt.control = make_pipe()
		attempt.process, attempt.pipe = start_process()
		if attempt.process == 0 {
			if attempt.milliseconds == 0 {
				close_pipe(attempt.control)
				begin_to_pause(control, attempt.pipe, attempt.until)
			}
			make_attempt(attempt^)
			end_now()
		}
		if attempt.milliseconds == 0 do close_pipe(control)
	}
	attempt.state = .Running
}

// Its token is free, and nothing of it runs or it is over.
note_work :: proc(q: ^Queue, attempt: ^Attempt) {
	if attempt.state != .Running do return
	give_token(attempt.token)
	spent := time.tick_since(attempt.started)
	attempt.work += spent
	attempt.last_work = spent
	q.work^ += spent
	strategy_counts[attempt.strategy].time += spent
	for position in attempt.checks do q.states[position].work += spent / time.Duration(len(attempt.checks))
	q.running -= 1
}

pause :: proc(q: ^Queue, attempt: ^Attempt, is_gone := false) {
	note_work(q, attempt)
	attempt.state = .Paused
	q.paused += 1
	attempt.spent = attempt.until
	log_attempt(attempt^)
	clear(&attempt.received)
	if is_gone do forget_process(q, attempt)
	else if q.paused > MOST_PAUSED {
		shortest: ^Attempt // is the one that is soon back where it was
		for other in q.attempts do if other.state == .Paused && (shortest == nil || other.spent < shortest.spent) do shortest = other
		forget_process(q, shortest)
		if shortest != attempt {
			shortest.rates = rates_of(q.states[shortest.checks[0]].outlook, shortest) // it takes longer now
			give_up_if_hopeless(q, shortest.checks[0])
		}
	}
	didnt_work(q, attempt, attempt.checks[0])
	if attempt.spent >= attempt.most do end_attempt(q, attempt)
}

// It can only begin again.
forget_process :: proc(q: ^Queue, attempt: ^Attempt) {
	stop_process(attempt.process)
	attempt.has_crashed = end_of_attempt(attempt)
	if attempt.state == .Paused do q.paused -= 1
	attempt.state = .Waiting
}

end_of_attempt :: proc(attempt: ^Attempt) -> (has_crashed: bool) {
	close_pipe(attempt.pipe)
	if attempt.milliseconds == 0 do close_pipe(attempt.control)
	return end_of(attempt.process) == .Failed
}

// Whatever it is doing
end_attempt :: proc(q: ^Queue, attempt: ^Attempt) {
	was_running := attempt.state == .Running
	note_work(q, attempt)
	if attempt.state != .Waiting do forget_process(q, attempt)
	if was_running do log_attempt(attempt^)
	if at, is_there := slice.linear_search(q.attempts[:], attempt); is_there do ordered_remove(&q.attempts, at)
}

end_all :: proc(q: ^Queue) { for len(q.attempts) > 0 do end_attempt(q, q.attempts[len(q.attempts)-1]) }

finish :: proc(q: ^Queue, attempt: ^Attempt) {
	end_attempt(q, attempt)
	if attempt.has_crashed && !verifier.has_crash {
		verifier.has_crash = true
		tell(.Note, line_of(verifier.theorem), verifier.theorem.name, "an attempt to prove it crashed, or Z3 didn't accept a formula. The others go on without it")
	}
	take_answers(q, attempt)
}

is_any_open :: proc(q: ^Queue) -> bool {
	for i in q.needed do if .Decided not_in q.states[i].flags && is_about_code(verifier.checks[i]) do return true
	return false
}

// and neither about a guess, nor about whether there is any input at all
is_about_code :: proc(check: Check) -> bool { return check.candidate == 0 && !check.is_about_requires }

drop_attempts :: proc(q: ^Queue, position: int) {
	#reverse for attempt in q.attempts do if len(attempt.checks) == 1 && attempt.checks[0] == position do end_attempt(q, attempt)
}

// There is no proof with what is known about the loops, but maybe with more, see assume_more(). And maybe with another induction, if there is no example.
give_up :: proc(q: ^Queue, position: int) {
	q.states[position].flags += {.Decided}
	drop_attempts(q, position)
	if len(verifier.inductions) < 2 || q.effort == .As_Before do return
	for way in 0..<len(verifier.inductions) do if way == verifier.checks[position].way || q.states[position].example != "" do end_induction(q, way)
}

// As soon as something isn't proved at once, all checks of the lemma are in the queue for each of its other inductions too, and the first one with a proof
// for all of them is enough.
try_other_inductions :: proc(q: ^Queue) {
	if len(q.others) == 0 do return
	if len(verifier.inductions) == 1 do add_inductions(q.others)
	q.others = nil
	for way in 0..<len(verifier.inductions) do if way != q.way do add_first(q, checks_with(way))
}

end_induction :: proc(q: ^Queue, way: int) {
	q.lost += {way}
	for i in checks_with(way) do if .Decided not_in q.states[i].flags do q.states[i].flags += {.Decided, .Gives_Up}
	#reverse for attempt in q.attempts do if verifier.checks[attempt.checks[0]].way == way do end_attempt(q, attempt)
	if way == q.way do for other in 0..<len(verifier.inductions) do if other not_in q.lost {
		q.way, q.needed = other, checks_with(other)
		return
	}
}

is_proved_with :: proc(states: []Check_State, way: int) -> bool {
	checks := checks_with(way)
	for i in checks do if .Proved not_in states[i].flags do return false
	return len(checks) > 0
}

// There is none at all. Then nobody needs a proof of the others, and they only get a short time.
fail :: proc(q: ^Queue) {
	if q.has_failed do return
	q.has_failed = true
	if q.effort == .Full do for i in q.needed do if .Decided not_in q.states[i].flags {
		q.states[i].flags += {.Gives_Up}
		give_up_if_hopeless(q, i)
	}
}

give_up_if_hopeless :: proc(q: ^Queue, position: int) {
	for attempt in q.attempts do if slice.contains(attempt.checks, position) {
		rate, _ := promise_of(q, attempt)
		if attempt.state == .Running || rate >= least_for(q, attempt) do return
	}
	give_up(q, position)
}

least_for :: proc(q: ^Queue, attempt: ^Attempt) -> f32 {
	least := LEAST
	return max(least[.Short if q.has_failed && q.effort == .Full else .Full if verifier.takes_its_time else q.effort], attempt.least, FOR_ONE_OF_MANY if verifier.is_one_of_many else 0)
}

// Z3 has given up because its patterns found nothing more, but what they find also depends on the random numbers. So that is the last thing to try.
ask_again :: proc(q: ^Queue, attempt: ^Attempt, position: int) {
	MOST_TIMES :: 2
	state, check := &q.states[position], verifier.checks[position]
	if q.effort != .Full && !verifier.takes_its_time || attempt.is_first || attempt.again == MOST_TIMES || check.candidate > 0 || check.is_about_requires || verifier.is_small || attempt.work > SLOW_MILLISECONDS * time.Millisecond do return
	add_attempt(q, Attempt{
		checks = attempt.checks, strategy = attempt.strategy, variant = attempt.variant, is_strict = attempt.is_strict, is_lean = attempt.is_lean, without = attempt.without, kind = attempt.kind, world = attempt.world,
		seed = attempt.seed + 10, again = attempt.again + 1, milliseconds = u32(clamp(3 * attempt.work / time.Millisecond, 100, SHORT_MILLISECONDS)), fixed = LAST, most = attempt.most,
	})
}

// Something else may have a better chance now.
didnt_work :: proc(q: ^Queue, attempt: ^Attempt, position: int) {
	state := &q.states[position]
	if .Decided in state.flags do return
	if attempt.milliseconds == 0 {
		note_failure(state.outlook, attempt.kind, attempt.until)
		for other in q.attempts do if other.milliseconds == 0 && other.checks[0] == position do other.rates = rates_of(state.outlook, other)
	}
	give_up_if_hopeless(q, position)
}

promise_of :: proc(q: ^Queue, attempt: ^Attempt) -> (rate: f32, until: u32) {
	is_other := verifier.checks[attempt.checks[0]].way != q.way
	if attempt.milliseconds > 0 do return min(attempt.fixed, WITH_OTHERS) if is_other else attempt.fixed, 0
	slices := SLICES
	for end, i in slices do if end > attempt.spent && end <= attempt.most && attempt.rates[i] > rate do rate, until = attempt.rates[i], end
	return rate * (1 + BOOST * f32(has_worked[attempt.kind])) * (SHARE_OF_OTHERS if is_other else 1), until
}

may_ask_for_ideas :: proc() -> bool {
	theorem := verifier.theorem
	if verifier.has_tried_ideas || options.no_ideas || verifier.question != nil || theorem.is_about_axioms || theorem.lit == nil || theorem.lemma != nil do return false
	return len(unsaid_clauses(theorem)) > 0 || may_learn_from_runs(theorem)
}

look_for_lemmas :: proc() -> (is_worth_it: bool) {
	theorem := verifier.theorem
	if theorem.lemma != nil || theorem.in_clauses || theorem.was_explored || verifier.has_explored do return false
	verifier.has_explored = true
	start := time.tick_now()
	verifier.guesses = explore(theorem)
	add_event({phase = "lemmas", outcome = "some" if len(verifier.guesses) > 0 else "none"}, time.tick_since(start))
	if options.attempts do log_line("  %s, %v: looked for lemmas, %d are worth a try", theorem.name, show_time(time.tick_since(start)), len(verifier.guesses))
	verifier.asks_for_lemmas = len(verifier.guesses) > 0
	return verifier.asks_for_lemmas
}
