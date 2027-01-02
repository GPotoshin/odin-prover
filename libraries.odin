package main

import "core:dynlib"
import "core:encoding/cbor"
import "core:fmt"
import "core:odin/ast"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"
import "core:time"

/*
A library is only made if something isn't proved, by the first theorem that needs it, and the other ones of these files wait for it.
Odin gets the generated files with -overlay, so nothing is written next to the real ones and their imports work.
*/

Broken_Run :: struct {
	line, stopped_line: int,
	goal: Goal, // if it is_clause
	input, detail, result, overflow, overflow_text, stopped: string,
	overflow_line, round: int,
	overflow_in: FF_Place,
	is_clause: bool,
	is_special: bool, // no other float has broken it
}

Unsure_Clause :: struct {
	goal: Goal,
	why: string,
}

Seen_Clause :: struct {
	goal: Goal,
	times, lost: int, // how often it was true or false, and how often that couldn't be calculated
}

Runs :: struct {
	is_there: bool,
	why_not: string,
	runs, rejected, maybe: int, // the last ones are those of the rejected ones where a requires can't be calculated
	broken: []Broken_Run,
	unsure: []Unsure_Clause, // the clauses that nothing is known about
	ideas: []bool, // which of them are true in all runs, see ideas.odin
	samples: [][][NUMBERS_IN_SAMPLES]i64, // for each loop
	seen: []Seen_Clause,
	endless: []Broken_Run, // maybe
	time: time.Duration,
}

SUPPORT := [?][2]string{{"ff_support.odin", #load("running/support.odin", string)}, {"ff_reals.odin", #load("running/reals.odin", string)}}
MOST_BUILDS :: 12

// The files that belong together, only one if each of them is a program, and none if there are only lemmas in .1prover files
files_with :: proc(source: ^Source_File) -> []^Odin_File {
	if source.file == nil do return nil
	for _, name in source.names do if strings.contains(name, "@") do return slice.clone([]^Odin_File{source.file})
	for file in source.owner.odin_files do if file.tree.pkg_name != source.file.tree.pkg_name do return slice.clone([]^Odin_File{source.file})
	return source.owner.odin_files[:]
}

make_library :: proc(folder: string, source: ^Source_File) -> (g: ^Generator, error: string) {
	files := files_with(source)
	off: map[string]string
	overlay := fmt.aprintf("%s/overlay.json", folder)
	odin := fmt.aprintf("%s/odin", strings.trim_right(ODIN_ROOT, "/"))
	platform := "-extra-linker-flags:-undefined dynamic_lookup" if ODIN_OS == .Darwin else "-ignore-warnings"
	out := fmt.aprintf("-out:%s/new.%s", folder, dynlib.LIBRARY_FILE_EXTENSION)
	built_here := [10]string{odin, "build", source.owner.directory, "-build-mode:dll", "-o:minimal", "-terse-errors", "-max-error-count:1000", fmt.aprintf("-overlay:%s", overlay), out, platform}
	built_in_a_copy := [9]string{odin, "build", fmt.tprintf("%s/package", folder), "-build-mode:dll", "-o:minimal", "-terse-errors", "-max-error-count:1000", out, platform}
	is_a_copy := source.owner.is_collection
	for build in 0..<MOST_BUILDS {
		// Something can turn out to be impossible after others have used it.
		for is_complete := false; !is_complete; {
			g = write_library(folder, source, files, off)
			is_complete = true
			for piece in g.pieces do if piece.is_off && piece.kind == .Pred && piece.key not_in off do off[piece.key], is_complete = piece.why, false
		}
		output, end := execute(built_in_a_copy[:] if is_a_copy else built_here[:], 60)
		// A package that other packages of the same collection import cannot have the support library inside it: what the support
		// library imports then goes round in a circle back to itself. The same files in a folder of their own are the same package
		// without the circle, so that is the second try.
		if end != .Done && !is_a_copy && (strings.contains(output, "Cyclic importation") || strings.contains(output, "refers to ")) && os.exists(fmt.tprintf("%s/package", folder)) {
			is_a_copy = true
			output, end = execute(built_in_a_copy[:], 60)
		}
		if end == .Done do return g, ""
		if options.log_runs {
			fmt.eprintln(output)
			for one, i in written_files do _ = os.write_entire_file(fmt.tprintf("%s/build_%d_%d.txt", folder, build, i), one.text)
		}
		first := ""
		found: [dynamic][2]string
		has_pred := false
		for line in strings.split_lines_iterator(&output) {
			if !strings.contains(line, "Error") do continue
			says := strings.clone(line[strings.index(line, "Error"):])
			at := line_of_error(line)
			if first == "" do first = fmt.aprintf("%s: %s", place(at), strings.trim_prefix(says, "Error: ")) if at > 0 else strings.clone(line)
			piece := piece_at(line)
			if piece > 0 && g.pieces[piece].key not_in off {
				append(&found, [2]string{g.pieces[piece].key, says})
				has_pred ||= g.pieces[piece].kind == .Pred
				continue
			}
			before := len(found)
			for one in g.pieces do if at > 0 && one.line == at && (one.kind == .Code && one.theorem == nil || one.kind == .Overflow) && one.key not_in off do append(&found, [2]string{one.key, says})
			if len(found) > before do continue
			for one in g.pieces do if one.kind == .Body && one.line <= at && at <= one.last_line && one.key not_in off do append(&found, [2]string{one.key, fmt.aprintf("Odin refuses line %d: %s", line_in_file(at), strings.trim_prefix(says, "Error: "))})
		}
		// What uses a broken pred has errors as well, but maybe only because of that.
		for pair in found do if !has_pred || strings.contains(pair[0], " Pred ") do if pair[0] not_in off do off[pair[0]] = pair[1]
		if len(found) == 0 do return g, fmt.aprintf("Odin says %s", first if first != "" else "nothing")
	}
	return g, "too much of it isn't Odin"
}

Written_File :: struct {
	path, text: string,
	spans: []Span,
	copied: string, // where the same text is when the package is built in a folder of its own
}

written_files: [dynamic]Written_File

// path(line:column) Error: ...
// The copy of a package, when it is built in a folder of its own, or the file where it really is.
file_in :: proc(path: string) -> ^Written_File {
	for &file in written_files do if len(file.copied) > 0 && file.copied == path do return &file
	for &file in written_files do if strings.has_suffix(path, file.path) || strings.has_suffix(file.path, path) do return &file
	return nil
}

piece_at :: proc(error: string) -> int {
	open := strings.index_byte(error, '(')
	if open < 0 do return 0
	if file := file_in(error[:open]); file != nil {
		rest := error[open+1:]
		line, _ := strconv.parse_int(strings.split_iterator(&rest, ":") or_else "")
		column, _ := strconv.parse_int(strings.split_iterator(&rest, ")") or_else "")
		at := 0
		for _ in 1..<line {
			next := strings.index_byte(file.text[at:], '\n')
			if next < 0 do return 0
			at += next + 1
		}
		before := file.text[:min(at + column, len(file.text))]
		ended: map[int]int
		for {
			found := strings.last_index(before, "/*ff")
			if found < 0 do return 0
			number := before[found+5:]
			piece, _ := strconv.parse_int(number[:max(strings.index_byte(number, '*'), 0)])
			if before[found+4] == '-' do ended[piece] += 1
			else if ended[piece] > 0 do ended[piece] -= 1
			else do return piece
			before = before[:found]
		}
	}
	return 0
}

// path(line:column) Error: ... is about this line in the text of the package, or 0
line_of_error :: proc(error: string) -> int {
	open := strings.index_byte(error, '(')
	if open < 0 do return 0
	return original_line(error[:open], strconv.parse_int(error[open+1:open+1+max(strings.index_byte(error[open+1:], ':'), 0)]) or_else 0)
}

// Somebody can pass a procedure that stops. That says nothing about the one that calls it.
is_in_its_code :: proc(theorem: ^Theorem, line: int) -> bool {
	is_inside :: proc(theorem: ^Theorem, line: int) -> bool { return line_of(theorem) <= line && line <= theorem.lit.end.line }
	if theorem.lit == nil || is_inside(theorem, line) do return true
	for list in ([][]^Theorem{verifier.procs, verifier.helpers}) do for other in list do if !theorem.runs[other] && is_inside(other, line) do return false
	return true
}

// The line in the text of the package for one in a generated file
original_line :: proc(path: string, line: int) -> int {
	if file := file_in(path); file != nil && len(file.spans) > 0 {
		at := 0
		for _ in 1..<line do at = min(at + strings.index_byte(file.text[at:], '\n') + 1, len(file.text))
		end := at + max(strings.index_byte(file.text[at:], '\n'), 0)
		for span in file.spans do if span.length > 0 && span.at < end && span.at + span.length > at {
			from := span.from + max(at - span.at, 0)
			// not in the blanks before a statement
			for from < span.from + span.length - 1 && strings.is_space(rune(verifier.file.src[from])) do from += 1
			return strings.count(verifier.file.src[:from], "\n") + 1
		}
	}
	return 0
}

own_declaration :: proc(g: ^Generator, theorem: ^Theorem) -> ^ast.Value_Decl {
	for value_decl in decls_of(g.tree) do for value in value_decl.values do if lit, is_lit := value.derived_expr.(^ast.Proc_Lit); is_lit && lit.pos.offset == theorem.lit.pos.offset do return value_decl
	return nil
}

write_library :: proc(folder: string, source: ^Source_File, files: []^Odin_File, off: map[string]string) -> ^Generator {
	g := new(Generator)
	append(&g.pieces, Piece{})
	clear(&written_files)
	g.off = off
	g.tree, _ = parse_odin(source.path, verifier.file.src)
	text := strings.builder_make()
	theorems: [dynamic]^Theorem
	// Without the lemmas that 1prover has found: they come and go, and every process has to give the same numbers to the pieces.
	for theorem in verifier.all do if !theorem.is_discovered && (theorem.lit != nil || theorem.lemma != nil) {
		its := source_of(line_of(theorem))
		if its == nil || theorem.real != nil && theorem.owner != source.owner || theorem.is_about_axioms || theorem.is_about_definitions do continue
		if theorem.lemma == nil && (its.file == nil || !slice.contains(files, its.file)) do continue
		if theorem.lemma != nil && its.owner != source.owner do continue
		if theorem.lemma == nil && own_declaration(g, theorem) == nil do continue // it is inside of another one
		g.tests[theorem] = add_piece(g, {kind = .Test, theorem = theorem, line = line_of(theorem), what = theorem.name})
		append(&theorems, theorem)
	}
	// Loading the library must not run anything.
	for value_decl in decls_of(g.tree) {
		if plain_name(value_decl.names[0]) == "main" do add_edit(g, value_decl.names[0].pos.offset, "ff_main_of_package", 0, len("main"), .Between)
		for attribute in value_decl.attributes do for part in attribute.elems do if name := text_of_code(part); name == "init" || name == "fini" do add_edit(g, attribute.pos.offset, "", 0, attribute.end.offset - attribute.pos.offset, .Between)
	}
	write_types(g)
	write_type_invariants(g)
	for theorem in theorems {
		if theorem.lemma != nil {
			if theorem.lemma.body != nil do write_test(g, theorem, nil, nil)
			continue
		}
		for value_decl in decls_of(g.tree) do for value in value_decl.values do if lit, is_lit := value.derived_expr.(^ast.Proc_Lit); is_lit && lit.pos.offset == theorem.lit.pos.offset {
			if !write_body(g, value_decl, lit, theorem) do continue
			write_procedure(g, theorem, lit, value_decl)
			write_test(g, theorem, lit, value_decl)
		}
	}
	// Without clauses a procedure could still go on forever.
	for value_decl in decls_of(g.tree) do if its := source_of(value_decl.pos.line); its != nil && its.file != nil && slice.contains(files, its.file) do for value in value_decl.values {
		lit := value.derived_expr.(^ast.Proc_Lit) or_continue
		is_theorem := false
		for theorem in theorems do is_theorem ||= theorem.lit != nil && theorem.lit.pos.offset == lit.pos.offset
		if is_theorem || lit.body == nil || plain_name(value_decl.names[0]) == "main" || !write_body(g, value_decl, lit) do continue
		body := lit.body.derived_stmt.(^ast.Block_Stmt)
		piece := add_piece(g, {kind = .Code, line = lit.pos.line, what = "a procedure"})
		add_edit(g, body.open.offset + 1, fmt.aprintf("\n%sff_enter()\ndefer ff.depth -= 1\n", run_context(lit)), piece)
		write_calculations(g, lit.body)
		g.theorem = &Theorem{lit = lit}
		for loop in find_loops(lit.body) do write_loop(g, loop)
	}
	write_preds(g)
	written: [dynamic][2]string
	os.make_directory(fmt.tprintf("%s/package", folder))
	write :: proc(written: ^[dynamic][2]string, folder, path, text: string, spans: []Span = nil) {
		name := fmt.aprintf("%s/%d.odin", folder, len(written))
		_ = os.write_entire_file(name, text)
		append(written, [2]string{path, name})
		// The same package in a folder of its own, under the names that the file suffixes and the imports need, for when it can't be
		// built where it is. A file that is left out of the package is not in the copy at all.
		copied := ""
		if text != "" {
			copied = fmt.aprintf("%s/%s", fmt.tprintf("%s/package", folder), path[strings.last_index(path, "/") + 1:])
			_ = os.write_entire_file(copied, text)
		}
		append(&written_files, Written_File{path, text, spans, copied})
	}
	for file in source.owner.odin_files {
		path := real_path(file.path)
		if !slice.contains(files, file) {
			append(&written, [2]string{path, ""})
			continue
		}
		its: ^Source_File
		for &one in verifier.sources do if one.file == file && one.owner == source.owner do its = &one
		from, to := offsets_of(its)
		b: strings.Builder
		inside: [dynamic]Edit
		for edit in g.edits do if edit.offset >= from && edit.offset <= to do append(&inside, edit)
		spans := write_with_edits(g, &b, from, to, inside[:])
		text := strings.to_string(b)
		// In the text of the whole package the first lines of a file are blank.
		old := file.tree.src[:file.tree.pkg_decl.end.offset]
		head := fmt.tprintf("%s%s%s", old[:strings.last_index(old, file.tree.pkg_name)], LIBRARY_PACKAGE, own_imports(source.owner, text))
		text = fmt.aprintf("%s%s", head, text[len(old):])
		// The package declaration was replaced. Only the part of each
		// copied span after it still has a source location.
		for &span in spans {
			removed := clamp(len(old) - span.at, 0, span.length)
			span.from += removed
			span.length -= removed
			span.at = len(head) + max(span.at - len(old), 0)
		}
		text = without_marks_in(text, spans)
		write(&written, folder, path, text, spans)
	}
	for path in source.owner.left_out do append(&written, [2]string{real_path(path), ""})
	directory := real_path(source.owner.directory)
	for file in SUPPORT do write(&written, folder, fmt.aprintf("%s/%s", directory, file[0]), without_part(strings.replace(file[1], "package support", "package " + LIBRARY_PACKAGE, 1) or_else ""))
	strings.write_string(&text, strings.to_string(g.extra))
	for ghost in verifier.ghosts do fmt.sbprintf(&text, "%s: %s\n", ghost.name, code_of_type_name(ghost.type, nil))
	// The letters and texts that the code and the clauses look for
	letters: [dynamic]string
	for file in files do for token in code_tokens(file.tree) do if len(letters) < 24 && len(token.text) > 2 && token.text[0] == '\'' do add_once(&letters, token.text)
	fmt.sbprintf(&text, "@(rodata)\nff_letters := [?]rune{{%s}}\n", strings.join(letters[:] if len(letters) > 0 else {"'0'"}, ", "))
	for file in files do for token in code_tokens(file.tree) do if len(g.texts) < 48 && len(token.text) > 2 && token.text[0] == '"' do add_once(&g.texts, token.text)
	fmt.sbprintf(&text, "@(rodata)\nff_texts := [?]string{{%s}}\n", strings.join(g.texts[:] if len(g.texts) > 0 else {"\"a\""}, ", "))
	fmt.sbprintf(&text, "FF_CLAUSES :: %d\n@(rodata)\nff_tests := [?]proc() -> bool{{\n", len(g.pieces))
	for piece, i in g.pieces do if piece.kind == .Test && !g.pieces[i].is_off && (piece.theorem.lemma == nil || piece.theorem.lemma.body != nil) do fmt.sbprintf(&text, "%d = ff_test_%d,\n", i, i)
	fmt.sbprintf(&text, "%d = nil,\n}}\nff_procedure :: proc(i: int) -> (id: typeid, value: rawptr, name: string, is_pure: bool) {{\nswitch i {{\n", len(g.pieces))
	values := 0
	for theorem in theorems do if can_be, is_pure := can_be_a_value(theorem); can_be {
		name := name_in_file(theorem.name)
		fmt.sbprintf(&text, "case %d: return typeid_of(type_of(%s)), rawptr(%s), %q, %v\n", values, name, name, name, is_pure)
		values += 1
	}
	// Somebody could pass one without clauses too. What it does to others isn't known, so it isn't one of the pure ones.
	for helper in verifier.helpers do if helper.supported && !helper.may_be_stopped && helper.real == nil && !helper.lit.type.generic && own_declaration(g, helper) != nil {
		its := source_of(line_of(helper))
		if its == nil || its.file == nil || !slice.contains(files, its.file) || its.owner != source.owner || helper.key == "main" do continue
		fits := false
		for theorem in theorems do for param in theorem.params do fits ||= param.type != nil && param.type.kind == .Procedure && read_procedure_type(helper.lit.type) == param.type
		if !fits do continue
		name := name_in_file(helper.name)
		fmt.sbprintf(&text, "case %d: return typeid_of(type_of(%s)), rawptr(%s), %q, false\n", values, name, name, name)
		values += 1
	}
	fmt.sbprint(&text, "}\nreturn\n}\n")
	extra := without_marks(strings.to_string(text))
	write(&written, folder, fmt.aprintf("%s/ff_extra.odin", directory), fmt.aprintf("package %s%s\n%s", LIBRARY_PACKAGE, own_imports(source.owner, extra), extra))
	json: strings.Builder
	fmt.sbprint(&json, `{"Replace": {`)
	for pair, i in written do fmt.sbprintf(&json, "%s%q: %q", ", " if i > 0 else "", pair[0], pair[1])
	fmt.sbprint(&json, "}}")
	_ = os.write_entire_file(fmt.tprintf("%s/overlay.json", folder), strings.to_string(json))
	return g
}

// If Odin refuses what is in a procedure then nobody can run it, and it stops at once.
write_body :: proc(g: ^Generator, value_decl: ^ast.Value_Decl, lit: ^ast.Proc_Lit, theorem: ^Theorem = nil) -> bool {
	piece := add_piece(g, {kind = .Body, line = value_decl.pos.line, last_line = lit.end.line, what = plain_name(value_decl.names[0]), theorem = theorem})
	if !g.pieces[piece].is_off do return true
	if theorem != nil do switch_off(g, g.tests[theorem], g.pieces[piece].why)
	body := lit.body.derived_stmt.(^ast.Block_Stmt)
	add_edit(g, body.open.offset, fmt.aprintf("{{ %sff_stop(\"\") }}", run_context(lit)), 0, body.close.offset + 1 - body.open.offset, .Between)
	return false
}

LIBRARY_PACKAGE :: "ff_library" // because a package that is called like one of Odin's can't be built

without_part :: proc(text: string) -> string {
	from, to := strings.index(text, "// FF-ONLY-HERE"), strings.index(text, "// FF-END")
	if from < 0 do return text
	return fmt.aprintf("%s%s", text[:from], text[to:])
}

real_path :: proc(path: string) -> string {
	full, error := os.get_absolute_path(path, context.allocator)
	return full if error == nil else path
}

offsets_of :: proc(source: ^Source_File) -> (from, to: int) {
	line := 1
	for c, i in transmute([]byte)verifier.file.src {
		if line == source.first_line && from == 0 do from = i
		if c == '\n' do line += 1
		if line > source.last_line do return from, i
	}
	return from, len(verifier.file.src)
}

// The numbers in the code are often the ones where something changes.
constants_in_code :: proc(theorem: ^Theorem) -> (numbers: [dynamic]i128, floats: [dynamic]f64) {
	add :: proc(numbers: ^[dynamic]i128, floats: ^[dynamic]f64, text: string) {
		if n, ok := strconv.parse_i128(text); ok do add_once(numbers, n)
		if x, ok := strconv.parse_f64(text); ok do add_once(floats, x)
	}
	if theorem.lit != nil do for node in find_all(theorem.lit.body, ^ast.Basic_Lit) do if node.tok.kind == .Integer || node.tok.kind == .Float do add(&numbers, &floats, node.tok.text)
	props: [dynamic]^Ast_Node
	if theorem.lemma != nil do append(&props, theorem.lemma.body)
	for clause in clauses_of(theorem) do if clause.prop != nil do append(&props, clause.prop)
	for prop in props do for node in nodes_in(prop) do if node.type == .Int || node.type == .Float do add(&numbers, &floats, node.text)
	return
}

// The same shape as FF_Where_it_broke and FF_Broken_Report in running/support.odin. Only the shapes have to be the same, and the names are
// different because these files go into the same package as the support library when 1prover proves something about itself.
FF_Place :: enum { Code, Requires, Clause }

FF_Report :: struct {
	broken, stopped_line, overflow, size: int,
	round: int,
	overflow_in: FF_Place,
	runs, rejected, unsure: int,
	input, detail, result, stopped, stopped_file, overflow_text: string,
}

Explore :: proc "c" (watched, milliseconds: int, seed: u64, is_ieee: bool, constants, given: []i128, floats: []f64, reports: []FF_Report) -> int

End :: enum {
	Done,
	Stopped,
	Too_Long,
}

execute :: proc(arguments: []string, seconds: int) -> (output: string, end: End) {
	path := fmt.tprintf("%s/output_%d", folder_of_runs(), process_id())
	file, error := os.create(path)
	if error != nil do return "", .Stopped
	process, start_error := os.process_start({command = arguments, stdout = file, stderr = file})
	if start_error != nil {
		os.close(file)
		return fmt.aprintf("%s: Error: it can't be started, %v", arguments[0], start_error), .Stopped
	}
	state, wait_error := os.process_wait(process, time.Duration(seconds) * time.Second)
	if wait_error != nil {
		_ = os.process_kill(process)
		_, _ = os.process_wait(process)
		end = .Too_Long
	} else if !state.exited || state.exit_code != 0 do end = .Stopped
	os.close(file)
	text, _ := os.read_entire_file(path, context.allocator)
	os.remove(path)
	return string(text), end
}

MILLISECONDS_OF_RUNS :: 400
MILLISECONDS_WITH_IDEAS :: 1000 // with fewer runs some are true that nobody means, and then one has no turn that is needed
SECONDS_FOR_LIBRARY :: 20

Runs_Job :: struct {
	process: Process,
	pipe: Pipe,
	received: [dynamic]byte,
	started: time.Tick,
}

// In a process of its own, because the code can do anything. It isn't stopped when the proof is there: others may wait for the library that it compiles.
// So it lets go of the pipes of its job, or nobody would know that the job is over, and doesn't run anything if there is no job any more.
start_runs :: proc(theorem: ^Theorem) {
	if verifier.runs_job.process != 0 || is_known(verifier.runs) do return
	if why := why_not_run(theorem); why != "" {
		verifier.runs.why_not = why
		return
	}
	process, pipe := start_process()
	if process == 0 {
		if verifier.job_pipe != {} do close_pipe(verifier.job_pipe)
		if verifier.rival.is_there do for end in ([]Pipe{verifier.rival.from, verifier.rival.to}) do close_pipe(end)
		encoded, error := cbor.marshal(run_library(theorem))
		if error == nil do write_all(pipe, encoded)
		end_now()
	}
	verifier.runs_job = {process = process, pipe = pipe, started = time.tick_now()}
}

is_known :: proc(runs: Runs) -> bool { return runs.is_there || runs.why_not != "" }

// Only call it if there is something to read, or it waits.
take_runs :: proc() -> (is_finished: bool) {
	job := &verifier.runs_job
	if read_more(job.pipe, &job.received) do return false
	close_pipe(job.pipe)
	end_of(job.process)
	runs: Runs
	if len(job.received) == 0 || cbor.unmarshal(job.received[:], &runs) != nil do runs = {why_not = "a run crashed"}
	if !runs.is_there && runs.why_not == "" do runs.why_not = "nobody knows why"
	runs.time = time.tick_since(job.started)
	verifier.runs = runs
	job^ = {}
	return true
}

try_runs :: proc(theorem: ^Theorem) -> Runs {
	start_runs(theorem)
	for !is_known(verifier.runs) {
		if time.tick_since(verifier.runs_job.started) > (SECONDS_FOR_LIBRARY + 5) * time.Second do stop_process(verifier.runs_job.process)
		if wait_for({verifier.runs_job.pipe}, 200)[0] do take_runs()
	}
	return verifier.runs
}

// Z3 finds numbers that nobody guesses, like two with a product that overflows and is 7 then. So if no run has broken anything, then the
// next ones are made of the numbers in its examples. What these say about the code is true, whatever the example was about.
runs_like_examples :: proc(theorem: ^Theorem, states: []Check_State, runs: Runs) -> Runs {
	if verifier.has_tried_examples do return runs
	verifier.has_tried_examples = true
	numbers: [dynamic]i128
	for state in states do for i := 0; i < len(state.example); i += 1 {
		start := i
		for i < len(state.example) && state.example[i] >= '0' && state.example[i] <= '9' do i += 1
		n := strconv.parse_i128(state.example[start:i], 10) or_continue
		if start > 0 && state.example[start-1] == '-' do n = -n
		if !slice.contains(numbers[:], n) do append(&numbers, n)
	}
	slice.sort_by(numbers[:], proc(a, b: i128) -> bool { return abs(a) < abs(b) })
	return runs_with(theorem, numbers[:], runs)
}

// The sums of two of these overflow, or nearly do.
NEAR_THE_LIMITS := []i128{0, 1, -1, 2, 1 << 62, -1 << 62, 1 << 63 - 1, 1 << 63 - 2, -1 << 63, 1 - 1 << 63} // the large ones are the second half

runs_with :: proc(theorem: ^Theorem, numbers: []i128, runs: Runs) -> Runs {
	if !runs.is_there || len(runs.broken) > 0 || len(numbers) == 0 do return runs
	verifier.numbers_to_try = numbers
	return more_runs(theorem, runs)
}

// NaN, infinity and -0 come last, so that a mistake that any number shows is shown with a number.
runs_with_special_floats :: proc(theorem: ^Theorem, runs: Runs) -> Runs {
	has_some := false
	for param in theorem.params do has_some ||= has_floats(param.type)
	if !runs.is_there || len(runs.broken) > 0 || !has_some do return runs
	verifier.is_ieee = true
	others := more_runs(theorem, runs)
	for &one in others.broken do one.is_special = true
	return others
}

more_runs :: proc(theorem: ^Theorem, runs: Runs) -> Runs {
	verifier.runs = {}
	others := try_runs(theorem)
	others.time += runs.time
	if len(others.broken) > 0 do return others
	verifier.runs = runs
	verifier.runs.runs += others.runs
	verifier.runs.time = others.time
	return verifier.runs
}

// A run only gives the number of what it breaks. If this process numbers the pieces in another way than the one that has built the library, then
// every message would be about something else.
names_of_pieces :: proc(g: ^Generator) -> string {
	b: strings.Builder
	for piece in g.pieces do fmt.sbprintf(&b, "%v %s\n", piece.is_off, piece.key)
	return strings.to_string(b)
}

run_library :: proc(theorem: ^Theorem) -> (runs: Runs) {
	if !options.log_runs do hide_output() // or whoever reads what 1prover prints would wait for the end of this process too
	theorem := real(theorem)
	source := source_of(line_of(theorem))
	if source.file == nil do for &other in verifier.sources do if other.owner == source.owner && other.file != nil do source = &other
	key := fmt.aprintf("%s/%s_%s", folder_of_runs(), source.owner.name, hash_of(fmt.tprintf("%s%d", source.owner.directory, source.first_line if len(files_with(source)) == 1 else 0), theorem.key if len(verifier.collected.ideas) > 0 else "")[:8])
	path := fmt.aprintf("%s/library.%s", key, dynlib.LIBRARY_FILE_EXTENSION)
	failed := fmt.aprintf("%s/failed", key)
	g: ^Generator
	if os.make_directory(key) == nil {
		error: string
		g, error = make_library(key, source)
		numbers: strings.Builder
		// Only what was off from the beginning. The others turn out to be impossible again, and until then the pieces get the same numbers.
		for piece, why in g.off do fmt.sbprintf(&numbers, "%s\t%s\n", piece, first_line_of(why))
		_ = os.write_entire_file(fmt.tprintf("%s/off", key), strings.to_string(numbers))
		_ = os.write_entire_file(fmt.tprintf("%s/pieces", key), names_of_pieces(g))
		if error != "" do _ = os.write_entire_file(failed, error)
		else do os.rename(fmt.tprintf("%s/new.%s", key, dynlib.LIBRARY_FILE_EXTENSION), path)
	}
	for waited := 0; !os.exists(path) && !os.exists(failed); waited += 1 {
		if is_orphan() do end_now()
		if waited > SECONDS_FOR_LIBRARY * 100 do return {why_not = "Odin takes too long for it"}
		time.sleep(10 * time.Millisecond)
	}
	if os.exists(failed) {
		why, _ := os.read_entire_file(failed, context.allocator)
		return {why_not = string(why)}
	}
	if is_orphan() do end_now()
	if g == nil {
		off: map[string]string
		text, _ := os.read_entire_file(fmt.tprintf("%s/off", key), context.allocator)
		lines := string(text)
		for line in strings.split_lines_iterator(&lines) {
			piece, _, why := strings.partition(line, "\t")
			off[piece] = why
		}
		unused := fmt.aprintf("%s/%d", key, process_id())
		os.make_directory(unused)
		g = write_library(unused, source, files_with(source), off)
		names, _ := os.read_entire_file(fmt.tprintf("%s/pieces", key), context.allocator)
		if string(names) != names_of_pieces(g) do return {why_not = "its library was built for other clauses"}
	}
	test := g.tests[theorem]
	if test == 0 do return {why_not = "a procedure inside of another one isn't run by itself" if strings.contains(theorem.key, "@") && theorem.lemma == nil else "it isn't in the library"}
	if g.pieces[test].is_off do return {why_not = reason_of(g.pieces[test].why)}
	for piece in g.pieces do if piece.is_off && piece.kind == .Code && piece.theorem == theorem do return {why_not = reason_of(piece.why)}
	limit_seconds(5)
	library, loaded := dynlib.load_library(path)
	if !loaded do return {why_not = dynlib.last_error()}
	explore := cast(Explore)dynlib.symbol_address(library, "ff_explore")
	if explore == nil do return {why_not = "there is no ff_explore"}
	reports: [8]FF_Report
	constants, floats := constants_in_code(theorem)
	hide_output()
	count := explore(test, MILLISECONDS_WITH_IDEAS if len(verifier.collected.ideas) > 0 else MILLISECONDS_OF_RUNS, u64(options.seed + 1), verifier.is_ieee, constants[:], verifier.numbers_to_try[:], floats[:], reports[:])
	runs.is_there, runs.runs, runs.rejected, runs.maybe = true, reports[0].runs, reports[0].rejected, reports[0].unsure
	found := make([]Broken_Run, count)
	for &one, i in found {
		report := reports[i]
		piece := g.pieces[report.broken]
		overflow := g.pieces[report.overflow]
		goal := piece.goal
		if goal.kind == .Before_Loop && report.round > 0 do goal.kind = .After_Round
		one = {
			line = piece.line, goal = goal, round = report.round, is_clause = report.broken != 0, stopped_line = report.stopped_line if report.stopped_file == "" else original_line(report.stopped_file, report.stopped_line), stopped = report.stopped, input = report.input, detail = report.detail, result = report.result,
			overflow = overflow.what, overflow_line = overflow.line, overflow_text = report.overflow_text, overflow_in = report.overflow_in,
		}
	}
	broken, endless: [dynamic]Broken_Run
	for one in found do if one.is_clause || is_in_its_code(theorem, one.stopped_line) do append(&endless if one.stopped == ENDLESS else &broken, one)
	runs.broken, runs.endless = broken[:], endless[:]
	seen: [dynamic]Seen_Clause
	times_seen := cast(proc "c" (id: int) -> int)dynlib.symbol_address(library, "ff_times_seen")
	times_lost := cast(proc "c" (id: int) -> int)dynlib.symbol_address(library, "ff_times_lost")
	for piece, i in g.pieces do if piece.kind == .Clause && !piece.is_off && (piece.theorem == theorem || piece.goal.kind == .Call) do append(&seen, Seen_Clause{piece.goal, times_seen(i), times_lost(i)})
	runs.seen = seen[:]
	unsure: [dynamic]Unsure_Clause
	for piece in g.pieces do if piece.is_off && piece.kind == .Clause && piece.theorem == theorem do append(&unsure, Unsure_Clause{piece.goal, reason_of(piece.why)})
	runs.unsure = unsure[:]
	is_wrong := cast(proc "c" (id: int) -> bool)dynlib.symbol_address(library, "ff_is_wrong")
	runs.ideas = make([]bool, len(verifier.collected.ideas))
	for piece, i in g.pieces do if piece.kind == .Idea && !piece.is_off do runs.ideas[piece.idea] = !is_wrong(i) && times_seen(i) >= TIMES_SEEN
	samples_of := cast(proc "contextless" (loop: int) -> ^Samples)dynlib.symbol_address(library, "ff_samples_of")
	runs.samples = make([][][NUMBERS_IN_SAMPLES]i64, len(verifier.collected.loops))
	for i in 0..<min(len(verifier.collected.loops), MOST_LOOPS_WITH_SAMPLES) do if samples := samples_of(i); samples != nil do runs.samples[i] = samples.rows[:samples.count]
	return
}

ABOUT_REALS :: "it is about real numbers, and no program can calculate these exactly"

reason_of :: proc(why: string) -> string {
	why := why // only the last pred of a chain
	for strings.has_prefix(why, "the pred '") && strings.count(why, "the pred '") > 1 do why = why[strings.last_index(why, "the pred '"):]
	if at := strings.index(why, "Error: "); at >= 0 do return fmt.aprintf("%sOdin says: %s", why[:at], strings.trim_space(why[at+len("Error: "):]))
	if strings.contains(why, "Real") || len(why) > 1 && why[0] >= '0' && why[0] <= '9' && strings.contains(why, ".") do return ABOUT_REALS
	return why
}

// Why there was no run at all, or "" if there were some
why_never_run :: proc(runs: Runs) -> string {
	if !runs.is_there do return runs.why_not
	if runs.runs > 0 do return ""
	if runs.maybe > 0 do return "whether an input satisfies the requires can't be calculated"
	return fmt.aprintf("none of %d inputs satisfies the requires", runs.rejected)
}

// Running it must not do anything else than calculating.
why_not_run :: proc(theorem: ^Theorem) -> string {
	if theorem.has_utf16 do return "the example generator does not construct string16 values"
	if can_reach_nodes(theorem) do return "the example generator does not construct aliased heaps"
	if theorem.is_about_axioms do return "it is about the axioms"
	if theorem.is_about_definitions do return "it is about the definitions"
	if without_examples do return "examples are switched off"
	if (theorem.owner.is_collection || real(theorem).owner.is_collection) && !(options.try && source_of(line_of(theorem)).is_asked) do return "it is in a library"
	if theorem.lemma != nil do return ""
	seen: map[string]bool
	look :: proc(seen: ^map[string]bool, node: ^ast.Node) -> string {
		HARMLESS := []string{"fmt", "slice", "strings", "math", "bits", "sort", "mem", "intrinsics", "builtin", "runtime", "strconv", "utf8", "unicode", "rand"}
		for part in nodes_in(node) do #partial switch e in part.derived {
		case ^ast.Selector_Expr:
			name := plain_name(e.expr)
			if name == "" || slice.contains(HARMLESS, name) || strings.contains(e.field.name, "printf") && !strings.has_prefix(e.field.name, "print") && !strings.has_prefix(e.field.name, "eprint") && !strings.has_prefix(e.field.name, "fprint") do continue
			for source in verifier.sources do for tree in ([]^ast.File{source.file.tree if source.file != nil else nil}) do if tree != nil do for one in tree.imports {
				path := strings.trim(one.fullpath if one.fullpath != "" else one.relpath.text, "\"`")
				if !strings.has_prefix(path, "core:") && !strings.has_prefix(path, "vendor:") && !strings.has_prefix(path, "base:") do continue
				its_name := one.name.text if one.name.text != "" else path[max(strings.last_index_byte(path, '/'), strings.last_index_byte(path, ':'))+1:]
				if its_name == name do return fmt.aprintf("it uses %s", path)
			}
		case ^ast.Ident:
			if seen[e.name] do continue
			seen[e.name] = true
			value := find_declaration(e.name)
			if value == nil do continue
			if lit, is_lit := value.derived_expr.(^ast.Proc_Lit); is_lit && lit.body == nil do return fmt.aprintf("%s is foreign", e.name)
			if why := look(seen, value); why != "" do return why
		}
		return ""
	}
	return look(&seen, theorem.lit.body)
}

// The clauses that no run says anything about, and why
never_looked_at :: proc(runs: Runs) -> []string {
	found: [dynamic]string
	for one in runs.unsure do append(&found, fmt.aprintf("%s, %s", clause_of(one.goal), one.why))
	for one in runs.seen do if one.times == 0 && one.goal.kind != .Call do append(&found, fmt.aprintf("%s, %s", clause_of(one.goal), "it is about more than a run can calculate" if one.lost > 0 else "no run gets there"))
	return found[:]
}

report_only_runs :: proc(theorem: ^Theorem, runs: Runs) -> Proof_State {
	verifier.theorem = theorem
	for one in runs.broken do report_run(one)
	not_tried :: proc(why: string) { tell(.Not_Tried, line_of(verifier.theorem), verifier.theorem.name, "%s", why) }
	if why := why_never_run(runs); why != "" do not_tried(why)
	else do for why in never_looked_at(runs) do not_tried(why)
	return .Not_Proved if len(runs.broken) > 0 else .Not_Tried
}

ENDLESS :: "is still running"

report_endless :: proc(one: Broken_Run) {
	tell(.Not_Proved, line_of(verifier.theorem), verifier.theorem.name, "maybe it never ends")
	if one.input != "" do detail("with %s it is still running after thousands of steps", one.input)
	else do detail("it is still running after thousands of steps")
}

// The shortest decimal is what everybody writes for a float, but it can hide why an exact clause is wrong: 'it returns 0.1' for '#Real(result == 0.1)'.
show_exact_values :: proc(theorem: ^Theorem, one: Broken_Run) {
	show :: proc(type: ^Type, name, text: string) {
		if type == nil || !is_float(type) do return
		value, ok := strconv.parse_f64(text)
		if !ok || value != value || abs(value) >= 1e300 || value == 0 do return
		value = in_format(value, type.length)
		buffer: [1200]byte
		exact := strings.trim_right(strconv.write_float(buffer[:], value, 'f', 1080, 64), "0")
		exact = strings.trim_prefix(strings.trim_right(exact, "."), "+")
		shortest := strconv.write_float(buffer[1100:], value, 'f', -1, 64)
		if exact == strings.trim_prefix(strings.trim_right(strings.trim_right(shortest, "0"), "."), "+") do return
		detail("%s is exactly %s%s", name, exact[:min(len(exact), 45)], "..." if len(exact) > 45 else "")
	}
	inputs := one.input
	for part in strings.split_iterator(&inputs, ", ") do if name, _, value := strings.partition(part, " = "); value != "" {
		for param in theorem.params do if param.name == name do show(param.type, name, value)
	}
	if theorem.has_result do show(theorem.result.type, "the result", one.result)
}

// Everything in here has really happened, in the code that Odin has compiled.
report_run :: proc(one: Broken_Run) {
	theorem := verifier.theorem
	line, what := one.line, failure_of(one.goal)
	if !one.is_clause do line, what = one.stopped_line, fmt.tprintf("it stops %s, %s", "in the statement that begins here" if one.stopped == "a pointer is nil" else "here", one.stopped)
	else if one.goal.kind == .Call && one.stopped_line != 0 do line = one.stopped_line
	else if is_promise(one.goal) { // if it's clear which return that is
		at := 0
		for check in verifier.checks do if is_same_goal(check.goal, one.goal) do at = check.line if at == 0 || at == check.line else -1
		if at > 0 do line = at
	}
	if line == 0 do line = line_of(theorem)
	message := tell(.Wrong, line, theorem.name, "%s", what)
	message.goal = one.goal if one.is_clause else step(strings.clone(what, permanent_allocator))
	message.evidence = {input = one.input, result = one.result, state = one.detail, round = one.round if one.is_clause else -1}
	show_code(line)
	// A procedure without parameters has nothing to show but what came out of it.
	if one.input != "" do detail("with %s%s", one.input, fmt.tprintf(", it returns %s", one.result) if one.result != "" else "")
	else if one.result != "" do detail("it returns %s", one.result)
	if one.is_clause && strings.contains(one.goal.clause, REAL_MARK) do show_exact_values(theorem, one)
	if one.is_special do detail("without NaN, infinity and -0 no run has broken it, so a 'requires' may be missing")
	if one.round >= 0 && one.is_clause do detail("%s of the loop %s", "before the first round" if one.round == 0 else fmt.tprintf("after round %d", one.round), one.detail)
	else if one.detail != "" do detail("then %s", one.detail)
	if one.overflow == "" do return
	switch one.overflow_in {
	case .Code:     detail("%s on line %d overflows there: %s", one.overflow, line_in_file(one.overflow_line), one.overflow_text)
	case .Requires: detail("the requires only allows this because '%s' overflows in it: %s", one.overflow, one.overflow_text)
	case .Clause:   detail("'%s' overflows in this clause: %s", one.overflow, one.overflow_text)
	}
}
