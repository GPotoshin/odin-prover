package main

import "core:encoding/cbor"
import "core:c/libc"
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"
import "core:time"

/*
Everything that can be proved by itself is a job:

	this process    loads the files, and starts one process for each theorem
	a theorem       executes the procedure once, which leaves a list of checks, see theorems.odin
	an attempt      tries one strategy for one check, or the first one for a few of them, see solver.odin

A new process is a copy of the one that starts it, so nothing has to be handed over and nothing needs a lock. Every attempt starts
from the same state whatever else is running, and if Z3 crashes then only that attempt is lost. At any time only so many of them
work: there is a pipe with one token for each, as in make.
*/

Job_Kind :: enum u8 {
	Whole,
	First_Try, // a short one, because it could be that all it needs is a lemma from below
	Second_Try,
	Together, // then it is proved only if all others of its group are
	Quick,
	Exploring,
}

Theorem_Job :: struct {
	owner: ^Package,
	theorem: ^Theorem,
	kind: Job_Kind,
	without: []^Clause,
	entry: ^Log_Entry,
	mistake: Maybe(Mistake),
	question: Maybe(Asked),
	seed: int,
	time_with: time.Duration, // how long it took with the hint that is left out now
	unassumed: []^Ast_Node,
	switched_off: bit_set[Schema],
	process: Process,
	pipe: Pipe,
	received: [dynamic]byte,
	result: Theorem_Result,
}

Theorem_Result :: struct {
	needs_bits, needs_ieee: bool,
	state: Proof_State,
	is_wrong, is_blocked, may_not_end, has_floats, is_up_to_callers, was_run: bool,
	unseen: int,
	endings: []Way_To_End,
	assumed: [dynamic]string,
	uses, together, guesses: []string,
	how: How,
	facts: []Fact,
	schemas: [Schema]Schema_Count,
	strategies: [Strategy]Strategy_Count,
	axioms: []string,
	time: time.Duration,
	checks: int,
	slowest_check: Spot,
	was_stopped, budget_hit: bool,
	messages: []Message,
}

is_interrupted, is_a_part: bool

// -timeout stops the whole run, not only one answer of Z3: see note_time_up().
began_at: time.Tick
is_time_up: bool
TIMEOUT_EXIT :: 124

note_time_up :: proc() {
	if is_time_up || options.timeout == 0 || began_at == {} do return
	if time.tick_since(began_at) < time.Duration(options.timeout) * time.Second do return
	is_time_up = true
	log_line("")
	log_line("%s", paint(fmt.tprintf("the %d s of -timeout are over", options.timeout), .Yellow))
	is_interrupted = true
}

// With ctrl-c everything ends, but not without telling what is known by then and what took so long. A second one doesn't wait for that.
note_interrupt :: proc "contextless" () {
	if is_interrupted && !is_a_part do end_now(130)
	is_interrupted = true
}

End_Of_Process :: enum { Fine, Failed, Stopped }

end_after_interrupt :: proc() {
	// Finalize through the same dependency checks as a complete run.
	// No retry, proof cache or annotation may escape the interrupted phase.
	for pkg in packages do if !pkg.is_finished do finish_package(pkg)
	for entry in log_entries do entry.is_finished = true
	log_entry = add_log_entry()
	log_line("\n%s. Partial results: %s", stop_reason(), counts_since({}))
	finish_log_entry(log_entry)
	finish_run()
}

stop_reason :: proc() -> string {
	return fmt.aprintf("proof phase reached -timeout:%d", options.timeout) if is_time_up else "interrupted by user"
}

// All that look for an example in a small world have one token together that nobody else gets. Otherwise they would wait until the attempts
// to prove something have used up their time.
tokens, helper_tokens: Tokens

start_tokens :: proc(count: int) {
	make_tokens(&tokens, count)
	make_tokens(&helper_tokens, 1)
	listen_to_crashes()
	libc.atexit(proc "c" () { give_all_tokens() }) // Z3 ends the process itself after an error
}

// A process that crashes does this first, or the others would wait for them forever.
give_all_tokens :: proc "contextless" () { for pool in ([2]^Tokens{&tokens, &helper_tokens}) do for pool.held > 0 do give_token(pool) }

take_token :: proc(wait: bool) -> ^Tokens {
	for {
		if verifier != nil && verifier.is_small && try_token(&helper_tokens) do return &helper_tokens
		if try_token(&tokens) do return &tokens
		if is_orphan() do end_now(1)
		if !wait || is_interrupted do return nil
		wait_for(nil, 5 if verifier != nil && verifier.is_small else 200, &tokens)
	}
}

fail_to_start :: proc(what: string) -> ! {
	fmt.eprintfln("1prover can't start a proof: %s", what)
	os.exit(1)
}

MOST_SECONDS :: 600

started_by: int // 0 if nobody waits for this process, or if it doesn't matter to it

// A process whose output comes through a pipe. In the new one 'process' is 0 and the pipe is for writing.
start_process :: proc() -> (process: Process, pipe: Pipe) {
	from, to := make_pipe()
	original := process_id()
	process = copy_process()
	if process == 0 {
		started_by = original
		close_pipe(from)
		// Nested attempts and helpers must stay in the top-level job's
		// group so that a deadline can close every inherited result pipe.
		if !is_a_part do lead_a_group()
		is_a_part = true
		tokens.held, helper_tokens.held = 0, 0
		limit_seconds(MOST_SECONDS)
		return 0, to
	}
	close_pipe(to)
	return process, from
}

run_theorem_jobs :: proc(jobs: ^[dynamic]Theorem_Job, at_once: int, finished: proc(jobs: ^[dynamic]Theorem_Job, job: Theorem_Job)) {
	running: [dynamic]Theorem_Job
	next := 0
	interrupted: time.Tick
	defer show_progress(nil, 0)
	for (next < len(jobs) && !is_interrupted) || len(running) > 0 {
		note_time_up()
		if is_interrupted {
			if interrupted == {} do for job in running do interrupt_process(job.process)
			if interrupted == {} do interrupted = time.tick_now()
			if time.tick_since(interrupted) > 2 * time.Second do for job in running do stop_group(job.process)
		}
		for next < len(jobs) && len(running) < 2 * at_once && !is_interrupted {
			job := jobs[next]
			next += 1
			job.process, job.pipe = start_process()
			if job.process == 0 {
				prove_theorem(job)
				end_now()
			}
			append(&running, job)
		}
		show_progress(running[:], len(jobs) - next)
		pipes := make([]Pipe, len(running), context.temp_allocator)
		for job, i in running do pipes[i] = job.pipe
		#reverse for is_ready, i in wait_for(pipes, 200) {
			if !is_ready || read_more(running[i].pipe, &running[i].received) do continue
			job := running[i]
			// In order, so that the progress line doesn't shuffle as jobs finish.
			ordered_remove(&running, i)
			if finish_theorem(&job) {
				job.received, job.result = {}, {}
				inject_at(jobs, next, job)
				continue
			}
			finished(jobs, job)
		}
		free_all(context.temp_allocator)
	}
	for job in jobs[next:] do job.theorem.interrupted = true
}

prove_theorem :: proc(job: Theorem_Job) {
	log_entry = add_log_entry()
	verifier = &job.owner.verifier
	verifier.job_pipe = job.pipe
	verifier.question = job.question
	if job.seed != 0 do options.seed = job.seed
	switched_off += job.switched_off
	if mistake, is_one := job.mistake.?; is_one do make_mistake(mistake)
	for part in job.unassumed do part^ = {type = .Ident, text = "true", pos = part.pos, line = part.line}
	context.allocator = permanent_allocator
	theorem := job.theorem
	theorem.is_wrong, theorem.budget_hit = false, false // an earlier job said that, and this one can still find a proof
	if options.try {
		token := take_token(true)
		if token == nil do return
		// If nobody can say what a clause means then no run says anything about it. What only the proof doesn't support can still run.
		position := position_in_log()
		execute_theorem(job)
		is_understood := true
		for message in take_messages(position) do if message.kind == .Not_Verified {
			is_understood = false
			append(&log_entry.messages, message)
		}
		runs := runs_with_special_floats(theorem, try_runs(theorem)) if is_understood else Runs{why_not = "a clause can't be understood"}
		give_token(token)
		theorem.state = report_only_runs(theorem, runs) if is_understood else .Not_Tried
		encoded, error := cbor.marshal(Theorem_Result{state = theorem.state, is_wrong = len(runs.broken) > 0, was_run = runs.runs > 0, unseen = len(never_looked_at(runs)), time = runs.time, messages = all_messages()})
		if error == nil do write_all(job.pipe, encoded)
		return
	}
	is_short := job.kind != .Whole && job.kind != .Together && job.kind != .Exploring || theorem.is_about_axioms
	verifier.is_one_of_many = theorem.has_partner && (job.kind == .First_Try || job.kind == .Second_Try)
	if !is_short && job.kind != .Exploring && !without_examples do start_helper(job)
	token := take_token(true)
	if token == nil do return
	if theorem.is_ieee do limit_try_with_bits(theorem.with_numbers)
	start := time.tick_now()
	is_ready := execute_theorem(job)
	work := time.tick_since(start)
	if options.attempts do log_line("  %s, %v to execute it, %v", theorem.name, show_time(work), job.kind)
	add_event({phase = "execute", outcome = "ready" if is_ready else "not verified"}, work)
	give_token(token)
	result: Theorem_Result
	if verifier.needs_ieee && !verifier.is_ieee do result.needs_ieee = true
	else if verifier.needs_bits do result.needs_bits = true
	else if job.kind == .Exploring do result.guesses = explore(theorem)
	else if is_ready && job.question != nil && !verifier.was_asked do not_verified(job.question.?.line, "no statement begins there, or nothing ever gets there")
	else if is_ready {
		if question, is_asked := job.question.?; is_asked do only_checks_before(question)
		// The axioms are fine if there is no proof that they aren't.
		if prove_checks(is_short, &work) != theorem.is_about_axioms do theorem.state = .Proved
		result.checks, result.is_blocked = len(verifier.checks), verifier.is_blocked
		if options.schemas && theorem.state == .Proved do result.schemas = count_schemas(&work)
		if (options.keep || options.annotate != "") && theorem.state == .Proved do result.facts = facts_of(theorem, &work)
	}
	if verifier.asks_for_lemmas do theorem.state, result.guesses = .Postponed, verifier.guesses
	result.budget_hit = theorem.budget_hit
	result.was_stopped = is_interrupted
	result.state = theorem.state
	result.is_wrong = theorem.is_wrong
	result.may_not_end, result.has_floats, result.is_up_to_callers, result.endings = theorem.may_not_end, theorem.has_floats, theorem.is_up_to_callers, theorem.endings
	result.assumed = theorem.assumed
	result.uses, result.together, result.axioms = dependencies(theorem)
	result.time = work
	result.how, result.strategies = theorem.how, strategy_counts
	result.slowest_check = verifier.slowest_check
	result.messages = all_messages()
	encoded, error := cbor.marshal(result)
	if error == nil do write_all(job.pipe, encoded)
	if options.record != "" && theorem.state == .Proved && theorem.lemma == nil && job.kind == .Whole do record_ideas()
}

execute_theorem :: proc(job: Theorem_Job) -> bool {
	theorem := job.theorem
	verifier.has_bits, verifier.is_ieee = theorem.has_bits, theorem.is_ieee
	start_z3()
	verifier.theorem = theorem
	theorem.state = .Not_Tried
	for clause in job.without do clause.is_off = true
	define_procedures()
	verifier.theorem = theorem
	if theorem.is_about_definitions do return execute_definitions()
	return execute_axioms() if theorem.is_about_axioms else execute_lemma() if theorem.lemma != nil else execute_procedure()
}

finish_theorem :: proc(job: ^Theorem_Job) -> (again: bool) {
	close_pipe(job.pipe)
	end_of(job.process)
	context.allocator = permanent_allocator
	verifier = &job.owner.verifier
	is_unknown := cbor.unmarshal(job.received[:], &job.result) != nil
	if job.result.was_stopped || is_interrupted && is_unknown {
		job.theorem.interrupted = true
		job.theorem.state = .Not_Tried
		if job.entry != nil do add_messages(job.entry, job.result.messages)
		return
	}
	if is_unknown {
		job.result = {state = .Not_Tried}
		file, line := file_of_line(line_of(job.theorem))
		job.result.messages = slice.clone([]Message{{kind = .Not_Verified, file = strings.clone(file), line = line, theorem = job.theorem.name, text = "1prover or Z3 crashed", evidence = {round = -1}}})
	}
	if job.result.needs_bits {
		job.theorem.has_bits = true
		return true
	}
	if job.kind != .Exploring && try_with_bits(job) do return true
	if job.entry == nil || job.kind == .Exploring do return
	theorem, result := job.theorem, job.result
	theorem.budget_hit = result.budget_hit
	was_proved := result.state == .Proved
	if options.attempts && (theorem.is_discovered || job.kind != .Whole && !was_proved) do os.write_string(human_out, text_of_messages(result.messages))
	if job.kind == .Together do result.time += theorem.time
	if job.kind == .Second_Try {
		theorem.time += result.time
		if !was_proved do return
		forget_messages(job.entry)
		result.time = theorem.time
	}
	if theorem.lemma == nil && result.state == .Postponed {
		theorem.state, theorem.was_explored = .Postponed, true
		theorem.time_before = result.time
		if options.attempts do os.write_string(human_out, text_of_messages(result.messages))
		return
	}
	if was_proved do theorem.how = result.how
	theorem.schemas, theorem.strategies = result.schemas, result.strategies
	if len(result.facts) > 0 do theorem.facts = result.facts
	theorem.is_wrong, theorem.has_floats, theorem.is_up_to_callers, theorem.was_run, theorem.unseen, theorem.endings = result.is_wrong, result.has_floats, result.is_up_to_callers, result.was_run, result.unseen, result.endings
	theorem.assumed = result.assumed
	if job.kind == .First_Try && result.state == .Not_Proved {
		if !theorem.is_discovered || len(theorem.how.steps) > 0 do result.state = .Postponed
		theorem.state, theorem.time = result.state, theorem.time + result.time
		return
	}
	theorem.state, theorem.time = result.state, theorem.time_before + result.time
	if !take_dependencies(theorem, result.uses, result.together, result.axioms, result.may_not_end) && was_proved do theorem.state = .Not_Proved
	if job.kind == .Together {
		if theorem.state == .Proved do theorem.state, theorem.is_right_together = .Postponed, true
		theorem.how.was_together = true
	}
	if is_chosen(theorem.name) do note_time(&statistics.slowest_check, result.slowest_check)
	statistics.checks += result.checks
	add_messages(job.entry, result.messages)
	if theorem.lemma == nil && !is_proved(theorem) || is_proved(theorem) && len(theorem.found) == 0 do finish_log_entry(job.entry)
	return
}

quick_job :: proc(theorem: ^Theorem) -> Theorem_Job { return {owner = theorem.owner, theorem = theorem, kind = .Quick} }

is_proved_as_before :: proc(job: Theorem_Job) -> bool {
	return job.result.state == .Proved && job.result.may_not_end == job.theorem.may_not_end
}

leave_out :: proc(all, without: []$T, is_same: bool) -> (tried: T, next: []T) {
	kept: [dynamic]T
	append(&kept, ..without)
	position := 0
	if len(kept) > 0 {
		tried = kept[len(kept)-1]
		position, _ = slice.linear_search(all, tried)
		position += 1
		if !is_same do pop(&kept)
	}
	if position == len(all) do return tried, nil
	append(&kept, all[position])
	return tried, kept[:]
}

find_needless_hints :: proc(at_once: int) {
	jobs: [dynamic]Theorem_Job
	for pkg in packages do for theorem in pkg.verifier.all {
		if is_proved(theorem) && !theorem.trusted && is_chosen(theorem.name) && len(hints_of(theorem)) > 0 do append(&jobs, quick_job(theorem))
	}
	begin_entry()
	run_theorem_jobs(&jobs, at_once, proc(jobs: ^[dynamic]Theorem_Job, job: Theorem_Job) {
		is_same := is_proved_as_before(job)
		if len(job.without) == 0 && !is_same do return
		next := quick_job(job.theorem)
		is_worth_it := job.time_with > 0 && job.result.time > 2 * job.time_with + time.Second
		next.time_with = job.result.time if is_same && !is_worth_it else job.time_with
		tried: ^Clause
		tried, next.without = leave_out(hints_of(job.theorem), job.without, is_same && !is_worth_it)
		if tried != nil && is_same {
			tell(.Not_Needed, tried.line, job.theorem.name, "it is proved without '%s'%s", tried.text, fmt.tprintf(", but that takes %v instead of %v", show_time(job.result.time), show_time(job.time_with)) if is_worth_it else "")
		}
		if next.without != nil do append(jobs, next)
	})
}

hints_of :: proc(theorem: ^Theorem) -> []^Clause {
	hints: [dynamic]^Clause
	for clause in clauses_of(theorem) do #partial switch clause.type {
	case .Assert, .Use, .Label, .Invariant: append(&hints, clause)
	case .Decreases: if len(circle_of(theorem)) < 2 do append(&hints, clause)
	}
	return hints[:]
}


// For this run of 1prover, and main() deletes it at the end.
folder_of_runs :: proc() -> string {
	if runs_folder == "" {
		base, _ := os.temp_directory(context.allocator)
		runs_folder = options.runs_directory if options.runs_directory != "" else fmt.aprintf("%s/1prover_%d", strings.trim_right(base, "/"), process_id(), allocator = permanent_allocator)
		os.make_directory_all(runs_folder)
	}
	return runs_folder
}

runs_folder: string

delete_runs :: proc() { if runs_folder != "" && !options.log_runs && options.runs_directory == "" do os.remove_all(runs_folder) }
