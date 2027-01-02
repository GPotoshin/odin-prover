package main

import "base:runtime"
import "core:encoding/json"
import "core:fmt"
import "core:os"
import "core:reflect"
import "core:strings"
import "core:time"

Statistics :: struct {
	print_names: bool,
	files, lines, imported_files, unreadable, broken, without_clauses, not_compiling: int,
	trusted, supposed, found, proved, from_cache, failures_from_cache, not_proved, wrong, not_verified, unbroken, partly_tried, not_run: int,
	with_conditions: [Condition]int,
	conditional: int, // proved, with at least one
	time: time.Duration,
	failures: [dynamic]string,
	longest_path: int,
	slowest_proc, slowest_check: Spot,
	checks: int,
}

Spot :: struct {
	time: time.Duration,
	name, place, what: string,
}

note_time :: proc(slowest: ^Spot, spot: Spot) { if spot.time > slowest.time do slowest^ = spot }

show_time :: proc(duration: time.Duration) -> string {
	if duration >= time.Second do return fmt.tprintf("%.2f s", time.duration_seconds(duration))
	return fmt.tprintf("%.1f ms", time.duration_milliseconds(duration))
}

statistics: Statistics

WORTH_A_BUDGET :: 100

counts_since :: proc(before: Statistics) -> string {
	now := statistics
	parts: [dynamic]string
	add_count :: proc(parts: ^[dynamic]string, count: int, what: string, color: Color) {
		if count > 0 do append(parts, paint(fmt.aprintf("%d %s", count, what), color))
	}
	add_count(&parts, now.proved - before.proved, "proved", .Green)
	details: [dynamic]string
	for text, condition in ([Condition]string{.Ends = "if it terminates", .Finite = "if no float is NaN or infinite", .Axioms = "with axioms", .Trusted = "trusting others", .Not_Stopped = "if no ensure stops it", .Procedures = "if a procedure that it gets is there and changes nothing", .Variables = "if nobody changes a variable of a package"}) {
		if count := now.with_conditions[condition] - before.with_conditions[condition]; count > 0 do append(&details, fmt.aprintf("%d %s", count, text))
	}
	if len(details) > 0 && len(parts) > 0 do parts[0] = fmt.aprintf("%s (%s)", parts[0], strings.join(details[:], ", "))
	add_count(&parts, now.trusted - before.trusted, "trusted", .Yellow)
	add_count(&parts, now.supposed - before.supposed, "supposed", .Yellow)
	add_count(&parts, now.found - before.found, "found", .Green)
	wrong := now.wrong - before.wrong
	add_count(&parts, wrong, "wrong", .Red)
	add_count(&parts, now.not_proved - before.not_proved - wrong, "not proved", .Red)
	add_count(&parts, now.not_verified - before.not_verified, "not verified", .Red)
	add_count(&parts, now.unbroken - before.unbroken, "not broken by any run", .Green)
	add_count(&parts, now.partly_tried - before.partly_tried, "partly tried", .Yellow)
	add_count(&parts, now.not_run - before.not_run, "never ran", .Yellow)
	add_count(&parts, now.broken - before.broken, "mistake in the input" if now.broken - before.broken == 1 else "mistakes in the input", .Red)
	if len(parts) == 0 do append(&parts, "nothing to prove")
	add_count(&parts, now.not_compiling - before.not_compiling, "package that doesn't compile" if now.not_compiling - before.not_compiling == 1 else "packages that don't compile", .Red)
	return strings.join(parts[:], ", ")
}

has_failures :: proc() -> bool { return len(statistics.failures) > 0 || statistics.not_verified > 0 || statistics.unreadable > 0 || statistics.broken > 0 || statistics.not_compiling > 0 }

ENDLESS_EXIT :: 2

// One status for the CLI and the machine-readable report.
exit_status :: proc() -> int {
	if is_time_up do return TIMEOUT_EXIT
	if is_interrupted do return 130
	if has_failures() || report.error != "" || options.strict && is_conditional() do return 1
	if statistics.with_conditions[.Ends] > 0 do return ENDLESS_EXIT
	return 0
}

// With -strict only what holds without any condition counts.
is_conditional :: proc() -> bool { return statistics.conditional > 0 || statistics.trusted > 0 }

log_endless_exit :: proc() {
	if options.strict && is_conditional() && !has_failures() {
		log_line("exit 1, because of -strict: %d of %d proofs have a condition%s", statistics.conditional, statistics.proved, fmt.tprintf(", and %d are trusted without a proof", statistics.trusted) if statistics.trusted > 0 else "")
	}
	if exit_status() == ENDLESS_EXIT do log_line("exit 2: termination remains unproved for %d procedure%s", statistics.with_conditions[.Ends], "" if statistics.with_conditions[.Ends] == 1 else "s")
}

log_statistics :: proc() {
	stats := statistics
	total := stats.proved + stats.not_proved + stats.not_verified + stats.trusted + stats.supposed + stats.found + stats.unbroken + stats.partly_tried + stats.not_run
	if stats.print_names {
		log_line("")
		if len(stats.failures) > 0 {
			log_line("%s", paint("wrong:" if options.try else "not proved:", .Red))
			for failure in stats.failures do log_line("  %s", failure)
			log_line("")
		}
		log("%d file%s", stats.files, "" if stats.files == 1 else "s")
		if stats.imported_files > 0 do log(" and %d that they use", stats.imported_files)
		if stats.without_clauses > 0 do log(" (%d without clauses)", stats.without_clauses)
		if stats.unreadable > 0 do log(", %s", paint(fmt.tprintf("%d FAILED TO READ OR PARSE", stats.unreadable), .Red))
		log(", %d procedures and lemmas: ", total)
	} else if total < 2 {
		if total == 0 && !has_failures() do log_line("%s", counts_since({}))
		log_endless_exit()
		return
	}
	log_line("%s", counts_since({}))
	log("%s", show_time(time.tick_since(sections[0].start)))
	if stats.from_cache > 0 do log(", %d from the cache", stats.from_cache)
	if stats.failures_from_cache > 0 do log(", -cache:recheck tries %s once more", "the one that isn't proved" if stats.failures_from_cache == 1 else "what isn't proved")
	if options.times do log(", %d checks", stats.checks)
	if stats.time > 0 && stats.lines >= WORTH_A_BUDGET && options.only == "" && !options.mutate && options.stable == 0 {
		log(" for %d lines, %.1f s per 1000", stats.lines, time.duration_seconds(time.tick_since(sections[0].start)) * 1000 / f64(stats.lines))
	}
	if stats.time > 0 do log(", %s of work on %d processes at once", show_time(stats.time), job_count())
	log_line("")
	log_endless_exit()
	if stats.time == 0 || !stats.print_names && !options.times do return
	slowest := stats.slowest_proc
	if slowest.name != "" do log_line("slowest one:   %8s  %s: %s", show_time(slowest.time), slowest.place, slowest.name)
	// With -only the slowest check often belongs to what the chosen one calls, and its reason names it. The result is enough.
	slowest = stats.slowest_check
	if slowest.time > 0 && options.only == "" do log_line("slowest check: %8s  %s: %s, what it had to show: %s", show_time(slowest.time), slowest.place, slowest.name, slowest.what)
}

Report :: struct {
	schema_version: int, // 2 has everything that 1 had
	mode: string, // verify, test or ask
	proved: bool,
	exit_code: int,
	interrupted: bool,
	summary: string,
	error: string `json:",omitempty"`, // when nothing could be verified, like a file that isn't there
	lines: int,
	milliseconds, work_milliseconds: f64,
	counts: map[string]int, // by status
	question: Maybe(Answer_To_Question) `json:",omitempty"`,
	missing: []string, // names after -only that aren't there
	theorems: [dynamic]Reported_Theorem,
	messages: [dynamic]Reported_Message,
}

Reported_Theorem :: struct {
	name, file: string,
	line: int,
	result: string, // as a person reads it
	status: string, // one of STATUS_NAMES
	reason: string `json:",omitempty"`,
	from_cache: bool,
	milliseconds: f64,
	conditions: []string, // what the proof relies on besides the requires
	notes: []string,
}

Reported_Message :: struct {
	file: string,
	line: int,
	kind: string, // like WRONG, NOT PROVED or NOT VERIFIED
	theorem, text: string,
	details: []string,
	code: string `json:",omitempty"`,
	goal: string `json:",omitempty"`, // Return, Call, Before_Loop, ... and
	clause: string `json:",omitempty"`,
	evidence: Maybe(Evidence) `json:",omitempty"`, // only if it has happened in a run
}

report: Report

// The rows belong to the report, whatever happens later to the package that they are about.
add_row :: proc(rows: ^[dynamic]Reported_Theorem, row: Reported_Theorem, allocator: runtime.Allocator) {
	if rows.allocator.procedure == nil do rows.allocator = allocator
	append(rows, row)
	own_strings(&rows[len(rows)-1], Reported_Theorem, allocator)
}

// Nothing was verified, but a program that reads JSON should still get an answer.
write_error_report :: proc(message: string) {
	report.summary = "nothing was verified"
	report.error = message
	append(&report.messages, Reported_Message{file = options.file_name, kind = KIND_NAMES[.Not_Verified], text = message})
	write_report()
}

write_report :: proc() {
	report.exit_code = exit_status()
	report.interrupted = is_interrupted
	report.proved = report.exit_code == 0 && !options.try && statistics.proved > 0
	if report.error == "" do report.summary = counts_since({})
	report.lines = statistics.lines
	if len(sections) > 0 do report.milliseconds = time.duration_milliseconds(time.tick_since(sections[0].start))
	report.work_milliseconds = time.duration_milliseconds(statistics.time)
	report.schema_version, report.mode = 2, "test" if options.try else "ask" if options.ask != "" else "verify"
	names := reflect.enum_field_names(Goal_Kind)
	for entry in log_entries {
		finish_text(entry)
		row := &report.theorems[entry.result_index-1] if entry.result_index > 0 else nil
		for &message in entry.messages do if message.kind != .Text {
			has_goal := message.goal != {}
			append(&report.messages, Reported_Message{
				file = message.file, line = message.line, kind = KIND_NAMES[message.kind], theorem = message.theorem, text = message.text, details = message.details[:], code = message.code,
				goal = names[int(message.goal.kind)] if has_goal else "", clause = message.goal.clause, 
			})
			if message.kind == .Wrong && has_goal do report.messages[len(report.messages)-1].evidence = message.evidence
			// It may come from inside of a callee, and other packages can have the same names.
			if row == nil || !is_failure(message.kind) || row.reason != "" && message.kind != .Wrong do continue
			row.reason = message.text
			if message.theorem != "" && message.theorem != row.name do row.reason = fmt.aprintf("in %s — %s", message.theorem, message.text)
		}
	}
	text, error := json.marshal(report, {pretty = true, use_spaces = true, spaces = 2})
	if error != nil do fmt.panicf("the report can't be written: %v", error)
	os.write_string(os.stdout, fmt.tprintf("%s\n", text))
}
