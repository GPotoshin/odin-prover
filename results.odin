package main

import "core:fmt"
import "core:slice"
import "core:strings"
import "core:time"

finish_package :: proc(pkg: ^Package) {
	verifier = &pkg.verifier
	context.allocator = allocator_of(pkg)
	find_reliable(pkg)
	forget_found_lemmas(pkg)
	if !is_interrupted {
		write_proved_places(pkg)
		save_cache(pkg, true)
	}
	forget_unused_helpers(pkg)
	for theorem in verifier.all do finish_log_entry(theorem.entry)
	for &source in verifier.sources do if source.title != nil {
		log_to(source.results)
		log_results(&source)
		finish_log_entry(source.title)
		finish_log_entry(source.results)
	}
}

// With -only, or for one .1prover file, a lemma that somebody else wrote can be tried as a help. If nothing that was asked for relies on it in the
// end, then it is no news that it couldn't be proved.
forget_unused_helpers :: proc(pkg: ^Package) {
	is_asked :: proc(theorem: ^Theorem) -> bool { return source_of(line_of(theorem)).is_asked && is_asked_for(theorem) }
	is_used: map[^Theorem]bool
	for other in packages {
		verifier = &other.verifier
		for theorem in verifier.all do if is_asked(theorem) do for used in relied_on(theorem) do is_used[used] = true
	}
	verifier = &pkg.verifier
	for theorem in verifier.all do if !is_used[real(theorem)] && !is_asked(theorem) && !theorem.is_about_axioms && !theorem.is_about_definitions do forget_messages(theorem.entry)
}

find_reliable :: proc(pkg: ^Package) {
	for other in pkg.imports do find_reliable(other)
	for theorem in pkg.verifier.all {
		theorem.is_reliable = is_proved(theorem) && !theorem.interrupted
		if theorem.is_reliable && endless_in_clauses(theorem) != nil do theorem.is_reliable = false
	}
	axioms := pkg.verifier.about_axioms
	is_doubted := axioms != nil && axioms.state == .Not_Proved
	if is_doubted do axioms.is_reliable = true
	for changed := true; changed; {
		changed = false
		for theorem in pkg.verifier.all do if theorem.is_reliable && !theorem.is_about_axioms {
			for callee in theorem.calls do if !real(callee).is_reliable || is_used_for_other_numbers(theorem, callee) {
				theorem.is_reliable = false
				changed = true
			}
		}
		if !changed && is_doubted {
			is_doubted = false
			axioms.is_reliable = false
			for callee in axioms.calls do if !real(callee).is_reliable do axioms.is_reliable, axioms.state = true, .Proved
			changed = !axioms.is_reliable
		}
	}
}

// The value of a procedure that never returns can be anything, so also something that contradicts itself.
endless_in_clauses :: proc(theorem: ^Theorem) -> ^Theorem {
	for used in theorem.owner.verifier.procs do if theorem.needs[used] && used.in_clauses && !used.trusted && !used.needs[theorem] {
		for one in relied_on(used) do if may_not_terminate(one) do return one
	}
	return nil
}

some_of :: proc(names: []string) -> string {
	slice.sort(names)
	if len(names) > 5 do return fmt.aprintf("%s and %d more", strings.join(names[:4], ", "), len(names) - 4)
	return strings.join(names, ", ")
}

axioms_of :: proc(theorem: ^Theorem) -> []string {
	names: map[string]bool
	for used in relied_on(theorem) do for axiom in used.relies_on do names[axiom.name] = true
	return slice.map_keys(names) or_else nil
}

// What has to be true besides the requires, so that the proof says something about the program
Condition :: enum { Ends, Finite, Axioms, Trusted, Not_Stopped, Procedures, Variables }

conditions_of :: proc(theorem: ^Theorem) -> (texts: []string, kinds: bit_set[Condition]) {
	has_floats, trusted, stopping := false, map[string]bool{}, map[string]bool{}
	all := relied_on(theorem)
	has_bits := false
	for used in all do has_bits ||= used.is_ieee // there a NaN can be given to another one
	for used in all {
		has_floats ||= used.has_floats && (used == real(theorem) || !used.is_up_to_callers || has_bits)
		if used.trusted do trusted[used.name] = true
		else if used.may_be_stopped do stopping[used.name] = true
	}
	conditions: [dynamic]string
	add :: proc(conditions: ^[dynamic]string, kinds: ^bit_set[Condition], kind: Condition, format: string, arguments: ..any) {
		append(conditions, fmt.aprintf(format, ..arguments))
		kinds^ += {kind}
	}
	if slice.any_of_proc(all, may_not_terminate) do add(&conditions, &kinds, .Ends, "if it terminates")
	if has_floats do add(&conditions, &kinds, .Finite, "if no float is NaN or infinite")
	if axioms := axioms_of(theorem); len(axioms) > 0 do add(&conditions, &kinds, .Axioms, "relying on the axiom%s %s", "s" if len(axioms) > 1 else "", some_of(axioms))
	if len(trusted) > 0 do add(&conditions, &kinds, .Trusted, "trusting %s", some_of(slice.map_keys(trusted) or_else nil))
	if len(stopping) > 0 do add(&conditions, &kinds, .Not_Stopped, "if no ensure stops it in %s", some_of(slice.map_keys(stopping) or_else nil))
	tables: [dynamic]string
	for used in all do for name in used.tables do add_once(&tables, name)
	if len(tables) > 0 do add(&conditions, &kinds, .Variables, "if nobody changes %s", some_of(tables[:]))
	for text in real(theorem).assumed do add(&conditions, &kinds, .Procedures, "%s", text) // who calls it has shown that already
	return conditions[:], kinds
}

Status :: enum { Proved, Conditional, Refuted, Wrong_Clause, Inconclusive, Blocked, Unsupported, Invalid, Trusted, Supposed, Passed, Partly_Tried, Not_Run }

@(rodata) STATUS_NAMES := [Status]string{
	.Proved = "proved", .Conditional = "conditional", .Refuted = "refuted", .Wrong_Clause = "wrong clause", .Inconclusive = "inconclusive", .Blocked = "blocked", .Unsupported = "unsupported",
	.Invalid = "invalid", .Trusted = "trusted", .Supposed = "supposed", .Passed = "passed", .Partly_Tried = "partly tried", .Not_Run = "not run",
}

// Its clauses say nothing, or nothing that can be understood. Then no run and no proof counts.
is_invalid :: proc(theorem: ^Theorem) -> bool {
	if theorem.spec.broken do return true
	for _, spec in theorem.loops do if spec.broken do return true
	for message in theorem.entry.messages do if message.kind == .Not_Verified do return true
	return false
}

// What holds only under a condition is told without any flag, but shortly: a line for each condition.
log_conditions :: proc(names: map[string][dynamic]string) {
	conditions := slice.map_keys(names) or_else nil
	slice.sort(conditions)
	for condition in conditions do log_line("  %s: %s", condition, some_of(names[condition][:]))
}

log_results :: proc(source: ^Source_File) {
	Line :: struct {
		name, result, time: string,
		line: int,
		theorem: ^Theorem,
		notes: [dynamic]string,
		conditions: []string,
		is_blocked, is_help: bool,
	}
	lines: [dynamic]Line
	before := statistics
	work: time.Duration
	for theorem in verifier.all {
		if theorem.state == .Not_Needed || source_of(line_of(theorem)) != source do continue
		if theorem.is_about_axioms || theorem.is_about_definitions {
			statistics.time += theorem.time
			work += theorem.time
			if theorem.is_reliable do continue
			if theorem.state != .Not_Tried && theorem.is_about_axioms {
				names: [dynamic]string
				for lemma in theorem.calls do append(&names, lemma.name)
				tell(.Wrong, line_of(theorem), "", "the axioms contradict each other%s, so they would prove anything",
					fmt.aprintf(", as %s show%s", some_of(names[:]), "s" if len(names) == 1 else "") if len(names) > 0 else "")
			}
		}
		line := Line{name = theorem.name, theorem = theorem, result = "found" if theorem.is_discovered else "proved", time = "cache" if theorem.state == .In_Cache || theorem.is_failure_in_cache else strings.clone(show_time(theorem.time))}
		/*
		With -only it is the other way round than usual: what was asked about is what gets shown, and what it relies on is proved
		but not reported. The counts follow the lines, so that the file says "1 proved" and not "7 proved" above four lines that
		aren't there. A failure of something it relies on is not lost: find_reliable makes the one that was asked about fail too,
		and that one is counted and explained.
		*/
		is_shown := is_asked_for(theorem)
		is_listed := is_shown
		defer if is_listed do append(&lines, line)
		if theorem.is_discovered {
			if is_shown do statistics.found += 1
			continue
		}
		fail :: proc(theorem: ^Theorem) { append(&statistics.failures, fmt.aprintf("%s: %s", place(line_of(theorem)), theorem.name, allocator = permanent_allocator)) }
		has_evidence, has_wrong_help := false, false // what a run has shown stays true when the rest is interrupted
		for message in theorem.entry.messages do if message.kind == .Wrong {
			has_evidence ||= is_promise(message.goal)
			has_wrong_help ||= is_help(message.goal)
		}
		if !has_evidence && (theorem.interrupted || is_interrupted && theorem.state == .Postponed) {
			if is_shown {
				statistics.not_proved += 1
				fail(theorem)
				append(&line.notes, stop_reason())
				tell(.Stopped, line_of(theorem), theorem.name, "%s", line.notes[0])
			}
			line.result = "not proved"
			continue
		}
		if options.try && theorem.state != .Not_Proved && !is_invalid(theorem) {
			ran, is_all := theorem.was_run, theorem.unseen == 0
			if is_shown do statistics.unbroken += int(ran && is_all)
			if is_shown do statistics.partly_tried += int(ran && !is_all)
			if is_shown do statistics.not_run += int(!ran)
			line.result, line.time = "never ran" if !ran else "not broken" if is_all else "partly tried", ""
			continue
		}
		if theorem.state == .Not_Tried && !has_evidence {
			if is_shown do statistics.not_verified += 1
			if is_shown do fail(theorem)
			line.result, line.time = "not verified", ""
			continue
		}
		if theorem.trusted {
			if is_shown do statistics.trusted += 1
			line.result, line.time = "trusted", ""
			append(&line.notes, "without a proof")
			continue
		}
		if theorem.is_failure_in_cache {
			statistics.from_cache += 1
			statistics.failures_from_cache += 1
		} else if theorem.state != .In_Cache {
			if is_shown do note_time(&statistics.slowest_proc, {theorem.time, theorem.name, fmt.aprint(place(line_of(theorem)), allocator = permanent_allocator), ""})
			statistics.time += theorem.time
			work += theorem.time
		} else do statistics.from_cache += 1
		if !theorem.is_reliable {
			if is_shown do statistics.not_proved += 1
			if is_shown do fail(theorem)
			is_wrong := theorem.is_wrong || has_evidence
			if is_shown do statistics.wrong += int(is_wrong)
			has_only_wrong_help := has_wrong_help
			for message in theorem.entry.messages do has_only_wrong_help &&= message.kind != .Wrong || is_help(message.goal)
			line.is_help = has_only_wrong_help
			line.result = "wrong clause" if has_only_wrong_help && options.try else "wrong" if is_wrong else "not proved"
			if has_only_wrong_help do append(&line.notes, "a clause in it is wrong, and maybe not the code")
			if theorem.budget_hit && !is_wrong do append(&line.notes, "search budget exhausted")
			if is_proved(theorem) {
				others: [dynamic]string
				for callee in theorem.calls do if !real(callee).is_reliable || is_used_for_other_numbers(theorem, callee) do add_once(&others, callee.name)
				reason := some_of(others[:])
				if endless := endless_in_clauses(theorem); len(others) == 0 && endless != nil {
					reason = endless.name
					tell(.Not_Proved, line_of(theorem), theorem.name, "it is about what '%s' returns, but that may run for ever. A decreases for it has to say what gets smaller", reason)
				} else do tell(.Blocked, line_of(theorem), theorem.name, "it relies on %s, and that isn't proved", reason)
				append(&line.notes, fmt.aprintf("without %s", reason))
				line.is_blocked = true
			}
			continue
		}
		if is_shown do statistics.proved += 1
		others: [dynamic]string
		for member in theorem.together do if member != theorem do append(&others, member.name)
		if len(others) > 0 do append(&line.notes, fmt.aprintf("together with %s", some_of(others[:])))
		conditions, kinds := conditions_of(theorem)
		if is_shown {
			for kind in kinds do statistics.with_conditions[kind] += 1
			statistics.conditional += int(kinds != {})
		}
		append(&line.notes, ..conditions)
		line.conditions = conditions
		if options.attempts do for used in theorem.found do append(&line.notes, fmt.aprintf("with %s", used.name))
		is_listed = is_shown && (!options.watch || theorem.state != .In_Cache)
	}
	for axiom in verifier.axioms do if (options.only == "" || len(lines) > 0) && source_of(axiom.place.line) == source && (source.is_asked || len(lines) > 0) {
		statistics.supposed += 1
		append(&lines, Line{name = axiom.name, result = "supposed", line = axiom.place.line})
	}
	if options.json do for line in lines {
		one := Reported_Theorem{name = line.name, file = source.path, result = line.result, line = line_in_file(line.line) if line.line > 0 else 0}
		one.notes, one.conditions = line.notes[:], line.conditions
		status: Status
		switch line.result {
		case "proved", "found": status = .Conditional if len(line.conditions) > 0 else .Proved
		case "wrong":           status = .Refuted
		case "wrong clause":    status = .Wrong_Clause
		case "not proved":      status = .Wrong_Clause if line.is_help else .Blocked if line.is_blocked else .Inconclusive
		case "not verified":    status = .Invalid if is_invalid(line.theorem) else .Unsupported
		case "trusted":         status = .Trusted
		case "supposed":        status = .Supposed
		case "not broken":      status = .Passed
		case "partly tried":    status = .Partly_Tried
		case "never ran":       status = .Not_Run
		}
		one.status = STATUS_NAMES[status]
		if line.result != "found" do report.counts[STATUS_NAMES[status]] += 1
		if line.theorem != nil do one.line, one.from_cache, one.milliseconds = line_in_file(line_of(line.theorem)), line.theorem.state == .In_Cache || line.theorem.is_failure_in_cache, time.duration_milliseconds(line.theorem.time)
		if one.result == "not proved" || one.result == "not verified" || one.result == "wrong" || one.result == "wrong clause" {
			line.theorem.entry.result_index = len(report.theorems) + 1
			if len(one.notes) > 0 do one.reason = one.notes[0]
		}
		add_row(&report.theorems, one, permanent_allocator)
	}
	if (statistics.print_names || !source.is_asked) && (options.only == "" || len(lines) > 0) {
		if len(lines) == 0 && !source.is_asked do return
		if !source.is_asked do statistics.imported_files += 1
		is_good := statistics.not_proved == before.not_proved && statistics.not_verified == before.not_verified
		log_to(source.title)
		log_line("%s  %s  %s", paint(fmt.tprintf("%-*s", statistics.longest_path, path_in_collection(source.path)), .Bold),
			paint(fmt.tprintf("%9s", show_time(work) if work > 0 || !is_good else "cache" if statistics.from_cache > before.from_cache else ""), .Dim), counts_since(before))
	}
	if (statistics.print_names || !source.is_asked) && !options.all && !options.watch && options.only == "" {
		names: map[string][dynamic]string
		if source.is_asked do for line in lines do for condition in line.conditions {
			if condition not_in names do names[condition] = {}
			append(&names[condition], line.name)
		}
		log_conditions(names)
		return
	}
	width := 0
	for line in lines do if line.result != "found" do width = max(width, len(line.name))
	for line in lines do if line.result != "found" {
		color: Color = .Green if line.result == "proved" || line.result == "not broken" else .Yellow if line.result == "trusted" || line.result == "supposed" || line.result == "never ran" || line.result == "partly tried" else .Red
		log("  %-*s  %s  %s", width, line.name, paint(fmt.tprintf("%-12s", line.result), color), paint(fmt.tprintf("%9s", line.time), .Dim))
		if len(line.notes) > 0 do log("  %s", strings.join(line.notes[:], ", "))
		for len(log_entry.open.buf) > 0 && log_entry.open.buf[len(log_entry.open.buf)-1] == ' ' do pop(&log_entry.open.buf)
		log_line("")
	}
	if statistics.found == before.found do return
	log_line("  with lemmas that nobody has written:")
	for line in lines do if line.result == "found" do log_line("    %s  %s", line.name, paint(line.time, .Dim))
}
