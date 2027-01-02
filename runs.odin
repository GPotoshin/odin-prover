package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

/*
What isn't proved is tried: the package is written once more, with all clauses as Odin code in it, Odin makes a library out of that,
and there every procedure runs with thousands of inputs. So what breaks there is broken for sure, and nothing else is shown as an
example. The other way round it proves nothing.

	f :: proc(...)          becomes f_ff_body, and a new f looks at the clauses before and after it
	for x < n { ... }       becomes for { <invariants>  if !(x < n) do break  ... }
	a + b                   becomes ff_add(a, b), which notices an overflow
	forall, exists, pred    become loops and procedures
	Zahl, Nat               are an i128, and if even that isn't enough then nothing is said about the clause

Each of these is a Piece. If Odin has something against one of them then it is left out, and the rest is tried again without it. If it is
against a line of the code itself, then what was put into this line is left out, and if that doesn't help the whole procedure. What is in
every library is in running/support.odin.
*/

Piece :: struct {
	line: int,
	what: string,
	goal: Goal, // of a Clause
	kind: enum {Clause, Code, Test, Overflow, Pred, Idea, Body},
	last_line: int, // of a Body
	idea: int,
	theorem: ^Theorem,
	pred: ^Pred,
	is_off: bool,
	key, why: string, // two with the same key are the same line, so they are off together
}

Edit :: struct {
	offset, order, length: int,
	text: string,
	piece: int,
}

Code_Name :: struct {
	name, code: string,
	is_exact, is_element: bool,
	type: Type_Name, // as the clauses write it, or nothing
}

Generator :: struct {
	pieces: [dynamic]Piece,
	edits: [dynamic]Edit,
	theorem: ^Theorem,
	env: [dynamic]Code_Name,
	texts: [dynamic]string, // in the clauses, as candidates for an input
	b: ^strings.Builder,
	unique: int,
	in_ensures, in_body, in_requires, in_check: bool,
	is_at_entry: bool, // of the procedure that is called, where old(x) is x
	olds: [dynamic]string,
	preds: map[^Pred]int, // which piece it is
	waiting: [dynamic]^Pred,
	extra: strings.Builder,
	tests: map[^Theorem]int,
	tree: ^ast.File, // as it is written, because verifier.file has other names and loops in it
	lit: ^ast.Proc_Lit,
	off: map[string]string,
	why: string,
}

add_piece :: proc(g: ^Generator, piece: Piece) -> int {
	append(&g.pieces, piece)
	last := &g.pieces[len(g.pieces)-1]
	one_line, _ := strings.replace_all(piece.what, "\n", " ") // because the file with the ones that are off has a line for each
	last.key = fmt.aprintf("%d %v %s", piece.line, piece.kind, one_line)
	if why, is_off := g.off[last.key]; is_off do last.is_off, last.why = true, why
	return len(g.pieces) - 1
}

Edit_Kind :: enum { Whole, Begins, Ends, Closes, Between }

// So that it's known what an error is about: the last piece that began before it, and that hasn't ended yet.
marked :: proc(text: string, piece: int, kind := Edit_Kind.Whole) -> string {
	if kind == .Between do return text
	return fmt.aprintf("%s%s%s", "" if kind == .Ends || kind == .Closes else fmt.tprintf("/*ff+%d*/", piece), text, "" if kind == .Begins else fmt.tprintf("/*ff-%d*/", piece))
}

// At the same place first the end of an expression, the inner ones first, then the '}' of a loop, then what begins there.
add_edit :: proc(g: ^Generator, offset: int, text: string, piece: int, length := 0, kind := Edit_Kind.Whole) {
	order := len(g.edits)
	#partial switch kind {
	case .Ends:   order = -3_000_000 - order
	case .Closes: order = -2_000_000 + order // the inner loops are written first
	case:         order = -1_000_000 + order
	}
	append(&g.edits, Edit{offset, order, length, marked(text, piece, kind), piece})
}

cant_run :: proc(g: ^Generator, why: string) -> bool {
	if g.why == "" do g.why = strings.clone(why)
	return false
}

// Clauses ----------------------------------------------------------------------------------------------------------------------

write_preds :: proc(g: ^Generator) {
	for len(g.waiting) > 0 {
		pred := pop(&g.waiting)
		piece := g.preds[pred]
		if g.pieces[piece].is_off || pred.body == nil || pred.is_set do continue
		g.theorem = new_clone(Theorem{lemma = pred})
		clear(&g.env)
		b: strings.Builder
		g.b = &b
		poly: map[string]bool
		params: [dynamic]string
		count := len(pred.params) - len(pred.lengths)
		for slice_param, i in pred.lengths do append(&g.env, Code_Name{name = pred.params[count+i], code = fmt.aprintf("len(ff_p_%s)", pred.params[slice_param])})
		for name, i in pred.params[:count] {
			type := pred.types[i]
			// A recursive pred gets a map if it doesn't need the length, see definitions.odin.
			append(&params, fmt.aprintf("ff_p_%s: %s", name, fmt.tprintf("$ff_T%d", i) if type.name == "" && !type.is_procedure || type.is_map || type.is_elements && !gives_element(pred, i) else code_of_type_name(type, &poly)))
			append(&g.env, Code_Name{name = name, code = fmt.aprintf("ff_p_%s", name), is_exact = is_exact_type(type), type = type})
		}
		name, _ := name_of_pred(g, pred)
		result := result_of(pred)
		say(g, "%s :: proc(%s) -> (ff_value: %s) {{", name, strings.join(params[:], ", "), code_of_type_name(result, nil))
		say(g, "ff_enter()\ndefer ff.depth -= 1")
		if !code_into(g, pred.body, "ff_value = ", is_exact_type(result), cast_to_result(result), code_of_type_name(result, nil)) {
			switch_off(g, piece, g.why)
			g.why = ""
			continue
		}
		say(g, "return\n}}")
		write_extra(g, piece, strings.to_string(b))
	}
}

// first :: func(x: []$T) -> T: then the T has to be known.
gives_element :: proc(pred: ^Pred, param: int) -> bool {
	type := pred.types[param]
	inside := type.inside^ if type.inside != nil else type
	return type.is_elements && inside.is_polymorphic && inside.name == pred.result.name
}

// EVEN :: is_even_program(3) has the type that the pred on the right returns.
result_of :: proc(pred: ^Pred) -> Type_Name {
	if pred.result.name != "" || !pred.is_constant || pred.body.type != .Func && pred.body.type != .Ident || len(pred.body.meanings) == 0 do return pred.result
	return result_of(pred.body.meanings[0])
}

TO_REAL, TO_COMPLEX :: "ff_real(", "ff_complex("

// With '-> u8' it is one, whatever the body calculates with. The same as as_result() for the proofs.
cast_to_result :: proc(name: Type_Name) -> string {
	if is_real_type(name) do return TO_COMPLEX if name.name == EXACT_COMPLEX else TO_REAL
	if !is_just_a_name(name) || is_exact_type(name) do return ""
	type := type_named(name.name)
	return fmt.aprintf("%s(", name.name) if type != nil && (type.kind == .Int || type.kind == .Sized) else ""
}

write_extra :: proc(g: ^Generator, piece: int, text: string) {
	strings.write_string(&g.extra, marked(text, piece))
	strings.write_byte(&g.extra, '\n')
}

switch_off :: proc(g: ^Generator, piece: int, why: string) {
	if g.pieces[piece].is_off do return
	g.pieces[piece].is_off, g.pieces[piece].why = true, strings.clone(why)
}

// The code ---------------------------------------------------------------------------------------------------------------------

// The code that looks at a clause, or nothing if that isn't possible. 'form' has the condition in it, and maybe the number of the piece.
code_of_check :: proc(g: ^Generator, clause: ^Ast_Node, line: int, goal: Goal, round := "", by_caller := false) -> string {
	piece := add_piece(g, {kind = .Clause, line = line, what = failure_of(goal), goal = goal, theorem = g.theorem})
	if g.pieces[piece].is_off do return ""
	b: strings.Builder
	outer := g.b
	g.b = &b
	defer g.b = outer
	say(g, "if ff_begin_clause() {{")
	g.in_check = true
	condition, ok := code_of_node(g, clause)
	g.in_check = false
	if !ok {
		switch_off(g, piece, g.why)
		g.why = ""
		return ""
	}
	names, values: [dynamic]string
	types: map[^Ast_Node]bool
	for node in nodes_in(clause) do if node.type == .Var && node.type_name.name != IN_RANGE do for child in node.children do types[child] = true
	for node in nodes_in(clause) do if node.type == .Func {
		if node.text == "at" do types[last(node)] = true // a label
		else if is_name_of_type(node.text) do for child in node.children do types[child] = true
	}
	if !by_caller do for node in nodes_in(clause) do if node.type == .Ident && node.id == .None && len(node.meanings) == 0 && !types[node] {
		if is_name_of_type(node.text) || node.text in g.theorem.type_names || node.text == "Zahl" || node.text == "Nat" || node.text == "nil" || node.text == "true" || node.text == "false" || find_code_name(g, node.text) != nil || find_declaration(node.text) != nil || is_bound_in(clause, node.text) do continue
		is_param := false
		for param in g.theorem.params do is_param ||= param.name == node.text
		if is_param && !g.theorem.changed[node.text] do continue
		name := fmt.aprintf("%q", node.text)
		if slice.contains(names[:], name) do continue
		append(&names, name)
		append(&values, node.text)
	}
	fmt.sbprintf(&b, "ff_end_clause(%s, %d, %v, %s, {{%s}}%s%s)\n}}\n", condition, piece, by_caller, round if round != "" else "-1", strings.join(names[:], ", "), ", " if len(values) > 0 else "", strings.join(values[:], ", "))
	return marked(strings.to_string(b), piece)
}

// Nothing stops if it is wrong, it only isn't tried again.
code_of_idea :: proc(g: ^Generator, idea: Idea, number: int) -> string {
	piece := add_piece(g, {kind = .Idea, idea = number, line = line_of(g.theorem), what = idea.text, theorem = g.theorem})
	if g.pieces[piece].is_off do return ""
	b: strings.Builder
	outer := g.b
	g.b = &b
	defer g.b = outer
	say(g, "if !ff.wrong[%d] && ff_begin_clause() {{", piece)
	condition, ok := code_of_node(g, idea.node)
	if !ok {
		switch_off(g, piece, g.why)
		g.why = ""
		return ""
	}
	say(g, "ff_guess(%s, %d)\n}}", condition, piece)
	return marked(strings.to_string(b), piece)
}

is_bound_in :: proc(clause: ^Ast_Node, name: string) -> bool {
	for node in nodes_in(clause) do if node.text == name && (node.type == .Var || node.type == .Let) do return true
	return false
}

// At the beginning of a loop's body, and 'do' becomes braces
add_to_body :: proc(g: ^Generator, body: ^ast.Stmt, header_end: int, text: string, piece: int) {
	block, is_block := body.derived_stmt.(^ast.Block_Stmt)
	if is_block && !block.uses_do {
		add_edit(g, block.open.offset + 1, text, piece)
		return
	}
	only := block.stmts[0] if is_block && len(block.stmts) > 0 else body
	at := strings.last_index(source_text(header_end, only.pos.offset), "do")
	if at < 0 do return
	add_edit(g, header_end + at, fmt.aprintf("{{%s", text), piece, len("do"), .Begins)
	add_edit(g, only.end.offset, "\n}", piece, kind = .Closes)
}

write_loop :: proc(g: ^Generator, statement: ^ast.Stmt) {
	spec := g.theorem.loops[statement.pos.offset]
	line := statement.pos.line
	round := fmt.aprintf("ff_round_%d", line)
	checks: strings.Builder
	whole := add_piece(g, {kind = .Code, line = line, what = "a loop"})
	depth := len(g.env)
	defer resize(&g.env, depth)
	if over, is_over := statement.derived_stmt.(^ast.Range_Stmt); is_over && over.expr != nil && name_of_map(over.expr) != "" {
		append(&g.env, Code_Name{name = fmt.aprintf("%s%s", SEEN, name_of_map(over.expr)), code = fmt.aprintf("ff_seen(ff_whole_%d, ff_index_%d)", line, line)})
	}
	for clause in spec.clauses do if clause.type == .Invariant && !clause.is_off do strings.write_string(&checks, code_of_check(g, clause.prop, line, {kind = .Before_Loop, clause = clause.text}, round))
	has_ideas := false
	for idea, i in verifier.collected.ideas do if idea.loop == statement.pos.offset && real(g.theorem) == real(verifier.theorem) {
		strings.write_string(&checks, code_of_idea(g, idea, i))
		has_ideas = true
	}
	for loop, number in verifier.collected.loops do if number < MOST_LOOPS_WITH_SAMPLES && loop.offset == statement.pos.offset && len(loop.numbers) > 0 && real(g.theorem) == real(verifier.theorem) {
		values: [dynamic]string
		for i in 0..<NUMBERS_IN_SAMPLES do append(&values, fmt.aprintf("i64(%s)", loop.numbers[i]) if i < len(loop.numbers) else "0")
		fmt.sbprintf(&checks, "ff_sample(%d, {{%s}})\n", number, strings.join(values[:], ", "))
		has_ideas = true
	}
	is_native := g.pieces[whole].is_off || len(spec.clauses) == 0 && !has_ideas
	begin := fmt.aprintf("ff_step()\n%s", strings.to_string(checks))
	edit_head :: proc(g: ^Generator, whole: int, statement: ^ast.Stmt, round, before: string) {
		add_edit(g, statement.pos.offset, fmt.aprintf("{{\n%s := -1\n%s", round, before), whole, kind = .Begins)
		add_edit(g, statement.end.offset, "\n}", whole, kind = .Closes)
	}
	#partial switch s in statement.derived_stmt {
	case ^ast.For_Stmt:
		header_end := s.post.end.offset if s.post != nil else s.cond.end.offset if s.cond != nil else s.for_pos.offset
		if is_native {
			add_to_body(g, s.body, header_end, "\nff_step()\n", whole)
			return
		}
		edit_head(g, whole, statement, round, "")
		condition := ""
		if s.cond != nil {
			condition = fmt.aprintf("if !(%s) {{ break }}\n", rendered(g, s.cond.pos.offset, s.cond.end.offset))
			remove_edits(g, s.cond.pos.offset, s.cond.end.offset)
			add_edit(g, s.cond.pos.offset, "" if s.init != nil || s.post != nil else " ", whole, s.cond.end.offset - s.cond.pos.offset, .Between)
		}
		add_to_body(g, s.body, header_end, fmt.aprintf("\n%s += 1\n%s%s", round, begin, condition), whole)
	case ^ast.Range_Stmt:
		range, is_range := ast.strip_or_return_expr(s.expr).derived_expr.(^ast.Binary_Expr)
		is_range &&= range.op.kind == .Range_Half || range.op.kind == .Range_Full || range.op.kind == .Ellipsis
		is_simple := !s.reverse && s.init == nil && len(s.vals) >= 1 && len(s.vals) <= 2
		for value in s.vals do is_simple &&= plain_name(value) != ""
		if is_native || !is_simple {
			add_to_body(g, s.body, s.expr.end.offset, "\nff_step()\n", whole)
			return
		}
		names := [2]string{plain_name(s.vals[0]), "_"}
		if len(s.vals) == 2 do names[1] = plain_name(s.vals[1])
		index := names[0] if is_range && names[0] != "_" else fmt.aprintf("ff_index_%d", line)
		begin := begin
		from, to := s.vals[0].pos.offset, s.expr.end.offset
		head, before, inside: string
		if is_range {
			low, high := rendered(g, range.left.pos.offset, range.left.end.offset), rendered(g, range.right.pos.offset, range.right.end.offset)
			before = fmt.aprintf("ff_high_%d := %s\n", line, high)
			head = fmt.aprintf("%s := (ff_high_%d - ff_high_%d) + (%s); ; %s += 1", index, line, line, low, index)
			inside = fmt.aprintf("if !(%s %s ff_high_%d) {{ break }}\n", index, "<" if range.op.kind == .Range_Half else "<=", line)
			if names[1] != "_" do inside = fmt.aprintf("%s%s := %s_count\n", inside, names[1], index)
		} else {
			before = fmt.aprintf("ff_whole_%d := ff_elements(%s)\n", line, rendered(g, s.expr.pos.offset, s.expr.end.offset))
			head = fmt.aprintf("%s := 0; ; %s = ff_advance(ff_whole_%d, %s)", index, index, line, index)
			if names[1] != "_" do begin = fmt.aprintf("%s := ff_second(ff_whole_%d, %s)\n%s", names[1], line, index, begin) // or what belongs to the key
			inside = fmt.aprintf("if %s >= ff_how_many(ff_whole_%d) {{ break }}\n", index, line)
			if names[0] != "_" do inside = fmt.aprintf("%s%s := ff_current(ff_whole_%d, %s)\n", inside, names[0], line, index)
		}
		remove_edits(g, from, to)
		edit_head(g, whole, statement, round, before)
		add_edit(g, from, head, whole, to - from, .Between)
		add_to_body(g, s.body, to, fmt.aprintf("\n%s += 1\n%s%s", round, begin, inside), whole)
	}
}

rendered :: proc(g: ^Generator, from, to: int) -> string {
	b: strings.Builder
	inside: [dynamic]Edit
	for edit in g.edits do if edit.offset >= from && edit.offset + edit.length <= to && !g.pieces[edit.piece].is_off do append(&inside, edit)
	write_with_edits(g, &b, from, to, inside[:])
	return strings.to_string(b)
}

remove_edits :: proc(g: ^Generator, from, to: int) { #reverse for edit, i in g.edits do if edit.offset >= from && edit.offset + edit.length <= to do ordered_remove(&g.edits, i) }

// What is copied without a change: where it is now, and where it was
Span :: struct { at, from, length: int }

write_with_edits :: proc(g: ^Generator, b: ^strings.Builder, from, to: int, edits: []Edit) -> []Span {
	spans: [dynamic]Span
	slice.sort_by(edits, proc(a, b: Edit) -> bool { return a.offset < b.offset || a.offset == b.offset && a.order < b.order })
	at := from
	for edit in edits do if !g.pieces[edit.piece].is_off {
		if edit.offset < at do continue
		append(&spans, Span{len(b.buf), at, edit.offset - at})
		strings.write_string(b, source_text(at, edit.offset))
		// A marker after the division operator would start a line comment.
		if len(b.buf) > 0 && b.buf[len(b.buf)-1] == '/' && strings.has_prefix(edit.text, "/") do strings.write_byte(b, ' ')
		strings.write_string(b, edit.text)
		at = edit.offset + edit.length
	}
	append(&spans, Span{len(b.buf), at, to - at})
	strings.write_string(b, source_text(at, to))
	return spans[:]
}

// Keep the procedure's ABI and supply the runner context only inside it.
run_context :: proc(lit: ^ast.Proc_Lit) -> string {
	cc := lit.type.calling_convention.(string) or_else ""
	if strings.trim(cc, "\"`") == "contextless" do return "context = ff.run_context\n"
	return ""
}

write_calculations :: proc(g: ^Generator, body: ^ast.Node) {
	is_written :: proc(expression: ^ast.Expr) -> bool {
		_, is_literal := ast.strip_or_return_expr(expression).derived_expr.(^ast.Basic_Lit)
		return is_literal
	}
	call_for :: proc(kind: tokenizer.Token_Kind) -> string {
		#partial switch kind {
		case .Add, .Add_Eq: return "ff_add"
		case .Sub, .Sub_Eq: return "ff_sub"
		case .Mul, .Mul_Eq: return "ff_mul"
		}
		return ""
	}
	divide :: proc(g: ^Generator, left, right: ^ast.Expr, line: int) {
		if is_written(right) do return
		piece := add_piece(g, {kind = .Code, line = line, what = "a division"})
		add_edit(g, right.pos.offset, "ff_divisor(", piece, kind = .Begins)
		add_edit(g, right.end.offset, fmt.aprintf(", %d, %s)", line, text_of_code(left) if len(find_all(left, ^ast.Call_Expr)) == 0 else "false"), piece, kind = .Ends)
	}
	// A named untyped literal still takes its type from the surrounding
	// expression. Do not let a polymorphic helper default it to int.
	untyped: map[string]^ast.Value_Decl
	constants: [dynamic]^ast.Value_Decl
	for d in find_all(body, ^ast.Value_Decl) {
		if !d.is_mutable do append(&constants, d)
		for name in d.names {
			key := plain_name(name)
			if key in untyped || d.is_mutable || d.type != nil || len(d.values) != 1 {
				untyped[key] = nil
			} else do untyped[key] = d
		}
	}
	contextual :: proc(e: ^ast.Expr, untyped: map[string]^ast.Value_Decl) -> bool {
		e := strip_parens(e)
		if is_written(e) do return true
		if b, binary := e.derived_expr.(^ast.Binary_Expr); binary {
			return contextual(b.left, untyped) && (b.op.kind == .Shl || b.op.kind == .Shr || contextual(b.right, untyped))
		}
		d := untyped[plain_name(e)]
		return d != nil && e.pos.offset > d.end.offset
	}
	for node in nodes_in(body) {
		// A compile-time declaration cannot contain a run-time check.
		inside := false
		for d in constants do if node.pos.offset >= d.pos.offset && node.end.offset <= d.end.offset {
			inside = true
			break
		}
		if inside do continue
		#partial switch e in node.derived {
		case ^ast.Call_Expr: if built_in_called(e) == "make" && len(e.args) > 1 do for length in e.args[1:] {
			piece := add_piece(g, {kind = .Code, line = length.pos.line, what = "a length"})
			add_edit(g, length.pos.offset, "ff_length(", piece, kind = .Begins)
			add_edit(g, length.end.offset, ")", piece, kind = .Ends)
		} else if built_in_called(e) == "abs" && len(e.args) == 1 {
			piece := add_piece(g, {kind = .Overflow, line = e.pos.line, what = strings.clone(quoted(e)), theorem = g.theorem})
			add_edit(g, e.expr.pos.offset, "ff_abs", piece, len("abs"), .Between)
			add_edit(g, e.args[0].end.offset, fmt.aprintf(", %d", piece), piece, kind = .Ends)
		} else if built_in_called(e) == "clamp" && len(e.args) == 3 {
			piece := add_piece(g, {kind = .Code, line = e.pos.line, what = "a clamp"})
			add_edit(g, e.expr.pos.offset, "ff_clamp", piece, len("clamp"), .Between)
			if is_written(e.args[0]) { // it takes the type of the limits
				add_edit(g, e.args[0].pos.offset, "int(" if is_written(e.args[1]) && is_written(e.args[2]) else fmt.aprintf("type_of(%s)(", text_of_code(e)), piece, kind = .Begins)
				add_edit(g, e.args[0].end.offset, ")", piece, kind = .Ends)
			}
			add_edit(g, e.args[2].end.offset, fmt.aprintf(", %d", e.pos.line), piece, kind = .Ends)
		}
		else if len(e.args) == 1 && !is_written(e.args[0]) && read_enum(plain_name(e.expr)) != nil {
			piece := add_piece(g, {kind = .Code, line = e.pos.line, what = "a conversion"})
			add_edit(g, e.expr.pos.offset, "ff_member", piece, e.expr.end.offset - e.expr.pos.offset, .Between)
			add_edit(g, e.args[0].end.offset, fmt.aprintf(", %d, %s", e.pos.line, text_of_code(e.expr)), piece, kind = .Ends)
		}
		case ^ast.Unary_Expr:
			if e.op.kind != .Sub || is_written(e.expr) do continue
			piece := add_piece(g, {kind = .Overflow, line = e.op.pos.line, what = strings.clone(quoted(e)), theorem = g.theorem})
			add_edit(g, e.op.pos.offset, "ff_opposite(", piece, len(e.op.text), .Begins)
			add_edit(g, e.expr.end.offset, fmt.aprintf(", %d)", piece), piece, kind = .Ends)
		case ^ast.Binary_Expr:
			if e.op.kind == .Quo || e.op.kind == .Mod || e.op.kind == .Mod_Mod {
				divide(g, e.left, e.right, e.op.pos.line)
				continue
			}
			name := call_for(e.op.kind)
			if name == "" || constant(e).ast != nil do continue
			left := contextual(e.left, untyped)
			if left && contextual(e.right, untyped) do continue
			piece := add_piece(g, {kind = .Overflow, line = e.op.pos.line, what = strings.clone(quoted(e)), theorem = g.theorem})
			add_edit(g, e.left.pos.offset, fmt.aprintf("%s(", name), piece, kind = .Begins)
			if left {
				add_edit(g, e.left.pos.offset, fmt.aprintf("type_of(%s)(", text_of_code(e.right)), piece, kind = .Begins)
				add_edit(g, e.left.end.offset, ")", piece, kind = .Ends)
			}
			add_edit(g, e.op.pos.offset, ",", piece, len(e.op.text), .Between)
			add_edit(g, e.right.end.offset, fmt.aprintf(", %d)", piece), piece, kind = .Ends)
		case ^ast.Assign_Stmt:
			if (e.op.kind == .Quo_Eq || e.op.kind == .Mod_Eq || e.op.kind == .Mod_Mod_Eq) && len(e.lhs) == 1 && len(e.rhs) == 1 do divide(g, e.lhs[0], e.rhs[0], e.op.pos.line)
			name := call_for(e.op.kind)
			if name == "" || len(e.lhs) != 1 || len(e.rhs) != 1 || len(find_all(e.lhs[0], ^ast.Call_Expr)) > 0 do continue
			piece := add_piece(g, {kind = .Overflow, line = e.op.pos.line, what = strings.clone(quoted(e)), theorem = g.theorem})
			add_edit(g, e.op.pos.offset, fmt.aprintf("= %s(%s,", name, text_of_code(e.lhs[0])), piece, len(e.op.text), .Begins)
			add_edit(g, e.rhs[0].end.offset, fmt.aprintf(", %d)", piece), piece, kind = .Ends)
		}
	}
}

// Which statement is running, for those that can call something or use a pointer
write_lines :: proc(g: ^Generator, body: ^ast.Stmt, piece: int) {
	mark :: proc(g: ^Generator, statements: []^ast.Stmt, piece: int) {
		for statement in statements {
			#partial switch s in statement.derived_stmt {
			case ^ast.Case_Clause: continue
			case ^ast.For_Stmt: if s.label != nil do continue
			case ^ast.Range_Stmt: if s.label != nil do continue
			case ^ast.Block_Stmt, ^ast.Value_Decl:
				if declaration, is_one := s.(^ast.Value_Decl); !is_one || !declaration.is_mutable do continue
			case ^ast.Switch_Stmt: if s.label != nil do continue
			case ^ast.Type_Switch_Stmt: if s.label != nil do continue
			case ^ast.If_Stmt: if s.label != nil do continue
			}
			if len(find_all(statement, ^ast.Selector_Expr)) + len(find_all(statement, ^ast.Deref_Expr)) + len(find_all(statement, ^ast.Call_Expr)) == 0 do continue
			// #partial, #reverse and so on aren't in its position
			before := source_text(max(statement.pos.offset - statement.pos.column + 1, 0), statement.pos.offset)
			from := strings.last_index_byte(before, '#')
			if from < 0 || len(strings.fields(before[from:])) != 1 do from = len(before)
			add_edit(g, statement.pos.offset - len(before) + from, fmt.aprintf("ff.line = %d; ", statement.pos.line), piece)
		}
	}
	for node in nodes_in(body) do #partial switch n in node.derived {
	case ^ast.Block_Stmt: if !n.uses_do do mark(g, n.stmts, piece)
	case ^ast.Case_Clause: mark(g, n.body, piece)
	}
}

// What a clause wants to know with at(x, label)
write_snapshot :: proc(g: ^Generator, label: string, line, offset: int) {
	seen: [dynamic]string
	for other in clauses_of(g.theorem) do if other.prop != nil do for node in nodes_in(other.prop) do if node.type == .Func && node.text == "at" && last(node).text == label {
		for part in nodes_in(first(node)) do if part.type == .Ident && part.id == .None do add_once(&seen, part.text)
	}
	for name in seen {
		piece := add_piece(g, {kind = .Code, line = line, what = "a label"})
		known := find_code_name(g, name)
		add_edit(g, offset, fmt.aprintf("\nff_at_%s_%s := ff_clone(%s)\n", label, name, known.code if known != nil else name), piece)
	}
}

write_ghosts :: proc(g: ^Generator) {
	theorem := g.theorem
	if theorem.lit != nil do for label in labels_in(theorem.lit.body) do write_snapshot(g, label.name, label.pos.line, label.pos.offset)
	for ghost in theorem.ghosts do for clause in ghost.clauses do if !clause.is_off {
		#partial switch clause.type {
		case .Label:
			write_snapshot(g, clause.target, clause.line, ghost.offset)
		case .Ghost:
			piece := add_piece(g, {kind = .Code, line = clause.line, what = "a ghost"})
			if g.pieces[piece].is_off do continue
			b: strings.Builder
			g.b = &b
			say(g, "\nff.quiet += 1")
			value, ok := code_of_node(g, clause.prop, !clause.is_new)
			if !ok {
				switch_off(g, piece, g.why)
				g.why = ""
				continue
			}
			say(g, "%s %s ff_exactly(%s)\nff.quiet -= 1", clause.target, ":=" if clause.is_new else "=", value)
			add_edit(g, ghost.offset, strings.to_string(b), piece)
			if clause.is_new do append(&g.env, Code_Name{name = clause.target, code = clause.target, is_exact = !is_truth(g, clause.prop)})
		case .Assert:
			piece := len(g.pieces)
			text := code_of_check(g, clause.prop, clause.prop.line, {kind = .Assert, clause = clause.text})
			if text != "" do add_edit(g, ghost.offset, fmt.aprintf("\n%s", text), piece)
		}
	}
}

write_procedure :: proc(g: ^Generator, theorem: ^Theorem, lit: ^ast.Proc_Lit, value_decl: ^ast.Value_Decl) {
	body := lit.body.derived_stmt.(^ast.Block_Stmt)
	g.theorem = theorem
	clear(&g.env)
	clear(&g.olds)
	params: [dynamic]string
	i := 0
	if lit.type.params != nil do for field in lit.type.params.list {
		if field.type == nil {
			if enumeration, _ := enum_default(field.default_value); enumeration == nil do return
			for name in field.names do append(&params, plain_name(name))
			continue
		}
		_, is_variadic := field.type.derived_expr.(^ast.Ellipsis)
		pointer, is_pointer := field.type.derived_expr.(^ast.Pointer_Type)
		for name in field.names {
			append(&params, fmt.aprintf("%s%s", ".." if is_variadic else "", plain_name(name)))
			if is_pointer do #partial switch _ in pointer.elem.derived_expr {
			case ^ast.Dynamic_Array_Type, ^ast.Map_Type: append(&g.env, Code_Name{name = plain_name(name), code = fmt.aprintf("%s^", plain_name(name))})
			}
			i += 1
		}
	}
	for ghost in verifier.ghosts do append(&g.env, Code_Name{name = ghost.name, code = ghost.name, is_exact = is_exact_type(ghost.type), type = ghost.type})
	in_procedure := len(g.env)

	whole := add_piece(g, {kind = .Code, line = line_of(theorem), what = theorem.name, theorem = theorem})
	if g.pieces[whole].is_off do return
	g.in_body = true
	write_calculations(g, lit.body)
	write_ghosts(g)
	loops: [dynamic]^ast.Stmt
	for node in nodes_in(lit.body) do #partial switch s in node.derived {
	case ^ast.For_Stmt: append(&loops, s)
	case ^ast.Range_Stmt: append(&loops, s)
	}
	#reverse for loop in loops do write_loop(g, loop)
	write_lines(g, lit.body, whole)
	g.in_body = false
	resize(&g.env, in_procedure)
	olds :: proc(g: ^Generator) -> string {
		b: strings.Builder
		for name in g.olds {
			known := find_code_name(g, name)
			fmt.sbprintf(&b, "%s := ff_clone(%s)\n", name_of_old(name), known.code if known != nil else odin_name(name))
		}
		return strings.to_string(b)
	}
	add_edit(g, body.open.offset + 1, fmt.aprintf("\n%s%s", run_context(lit), olds(g)), whole)

	// The new one is behind it, in the same file.
	name := value_decl.names[0]
	add_edit(g, name.pos.offset, fmt.aprintf("%s_ff_body", text_of_code(name)), whole, name.end.offset - name.pos.offset, .Between)
	clear(&g.olds)
	count := 0
	named: [dynamic]string
	if lit.type.results != nil do for field in lit.type.results.list {
		for result in field.names do append(&named, plain_name(result))
		count += max(len(field.names), 1)
	}
	results := make([]string, count)
	for &result, j in results {
		has_name := j < len(named) && named[j] != "_" && named[j] != ""
		result = named[j] if has_name else fmt.aprintf("ff_result_%d", j)
		in_clauses := theorem.results[j].name if j < len(theorem.results) else name_of_result(theorem)
		append(&g.env, Code_Name{name = in_clauses, code = result})
		has_param := false
		for param in theorem.params do has_param ||= param.name == "result"
		if count == 1 && !has_param do append(&g.env, Code_Name{name = "result", code = result})
	}
	before, after: strings.Builder
	spec := &theorem.spec
	g.is_at_entry = true
	// Which witness fits a call, a run doesn't know. It only has the one for the procedure that it tries.
	for clause in spec.clauses do if clause.type == .Requires && !clause.is_off && !says_disjoint(clause) && !is_about_witness(clause) do strings.write_string(&before, code_of_check(g, clause.prop, line_of(theorem), {kind = .Call, whose = name_in_file(theorem.name), clause = clause.text}, by_caller = true))
	g.is_at_entry = false
	g.in_ensures = true
	for clause in spec.clauses do if clause.type == .Ensures && !clause.is_off {
		text := code_of_check(g, clause.prop, line_of(theorem), {kind = .Return, clause = clause.text})
		strings.write_string(&after, fmt.tprintf("if ff_owner == 0 {{\n%s}}\n", text) if text != "" && is_about_witness(clause, .Ensures) else text)
	}
	for rest in clauses_about_the_rest(theorem) do strings.write_string(&after, code_of_check(g, rest, line_of(theorem), {kind = .Write, clause = all_that_it_writes(theorem)}))
	for result in theorem.results do write_invariant_checks(g, &after, result.type, result.name if result.name != "" else name_of_result(theorem), "")
	for param in theorem.params do if theorem.changed[param.name] do write_invariant_checks(g, &after, param.type, param.name, fmt.tprintf(" for '%s'", param.name))
	g.in_ensures = false
	own := g.tests[theorem]
	all_results := strings.join(results, ", ")
	call := fmt.aprintf("%s_ff_body(%s)", text_of_code(name), strings.join(params[:], ", "))
	b: strings.Builder
	g.b = &b
	defer g.b = nil
	say(g, "\n%s :: %s {{", text_of_code(name), source_text(lit.type.pos.offset, body.open.offset))
	// What ends with a panic can't have a defer.
	end :: "ff.depth, ff.line = ff.depth - 1, ff_line"
	say(g, "%sff_line := ff.line", run_context(lit))
	equals := "=" if len(named) > 0 && !strings.contains(all_results, "ff_result_") else ":="
	if count > 0 do say(g, "if ff.quiet > 0 {{\nff_enter()\n%s %s %s\n%s\nreturn %s\n}}", all_results, equals, call, end, all_results)
	else do say(g, "if ff.quiet > 0 {{\nff_enter()\n%s\n%s\nreturn\n}}", call, end)
	fmt.sbprintf(&b, "if ff.depth > 0 {{\n%s}}\n", strings.to_string(before))
	say(g, "ff_owner := ff.owner\nff.owner = %d\ndefer ff.owner = ff_owner", own)
	strings.write_string(&b, olds(g))
	if count > 0 {
		say(g, "ff_enter()\n%s %s %s\n%s", all_results, equals, call, end)
		say(g, "if ff_owner == 0 do ff_told_result(%s)", all_results)
	} else do say(g, "ff_enter()\n%s\n%s", call, end)
	strings.write_string(&b, strings.to_string(after))
	say(g, "return %s\n}}", all_results)
	add_edit(g, value_decl.end.offset, strings.to_string(b), whole)
}

// The texts are the ones of the checks, see type_invariants().
write_invariant_checks :: proc(g: ^Generator, b: ^strings.Builder, type: ^Type, name, about: string) {
	if !has_type_invariant(type) do return
	known := find_code_name(g, name)
	code := known.code if known != nil else name
	before := len(g.env)
	defer resize(&g.env, before)
	append(&g.env, Code_Name{name = "it", code = code})
	for field in type.record.fields do append(&g.env, Code_Name{name = field.name, code = fmt.aprintf("%s.%s", code, field.name)})
	for invariant in verifier.type_invariants do if invariant.name == type.record.declared_name do for clause in invariant.clauses {
		strings.write_string(b, code_of_check(g, clause.prop, line_of(g.theorem), {kind = .Return, clause = clause.text, whose = fmt.aprintf("%s%s", invariant.name, about)}))
	}
}

// The T that can be any integer, if nothing else is said about it
integers_in :: proc(theorem: ^Theorem) -> []string {
	names: [dynamic]string
	if theorem.lit != nil do for condition in where_of(theorem.lit) {
		if name_of_integer(condition) == "" do return nil
		if type := theorem.type_names[name_of_integer(condition)]; type != nil && is_unknown_number(type) do add_once(&names, name_of_integer(condition))
	}
	return names[:]
}

// One run of a theorem: it makes an input, looks if that is allowed, and calls the procedure.
write_test :: proc(g: ^Generator, theorem: ^Theorem, written: ^ast.Proc_Lit, value_decl: ^ast.Value_Decl) {
	piece := g.tests[theorem]
	g.theorem = theorem
	clear(&g.env)
	if g.pieces[piece].is_off do return
	b: strings.Builder
	g.b = &b
	integers := integers_in(theorem)
	if len(integers) == 0 do say(g, "\nff_test_%d :: proc() -> bool {{\nff.is_in_input = true", piece)
	else {
		// What is only wrong without a sign, or if there are few bits, is found as well then.
		say(g, "\nff_test_%d :: proc() -> bool {{\nswitch ff_choose(3) {{", piece)
		widths := [3]string{"int", "u8", "i8"}
		for i in 0..<len(widths) {
			say(g, "case %d: return ff_test_%d_with(", i, piece)
			for _, j in integers do say(g, "%s,", widths[(i + j) % len(widths)])
			say(g, ")")
		}
		say(g, "}}\nreturn false\n}}\nff_test_%d_with :: proc($%s: typeid) -> bool {{\nff.is_in_input = true", piece, strings.join(integers, ", $"))
	}
	names, quoted_names: [dynamic]string
	make_param :: proc(g: ^Generator, name, type: string, is_procedure: bool, params: int) -> bool {
		if is_procedure {
			if params != 2 do return cant_run(g, "a parameter that is a procedure")
			say(g, "%s: %s = proc(a, b: $ff_T) -> bool {{ return a < b }}", name, type)
			return true
		}
		say(g, "%s: %s", name, type)
		say(g, "ff_make%s(&%s)", "_map" if strings.has_prefix(type, "map[") else "", name)
		return true
	}
	say(g, "ff.only_pure = %v", needs_pure_ones(theorem))
	ok := true
	call: string
	if written != nil {
		generic: [dynamic]string
		if written.type.params != nil do for field in written.type.params.list do for poly in find_all(field.type, ^ast.Poly_Type) {
			if name := poly.type.name; !slice.contains(generic[:], name) && !slice.contains(integers, name) {
				append(&generic, name)
				if poly.specialization == nil do say(g, "%s :: int", name)
				else do say(g, "%s :: %s", name, without_dollars(text_of_code(poly.specialization)))
			}
		}
		if written.type.params != nil do for field in written.type.params.list do if id := type_of_types(field); id != nil && !slice.contains(integers, plain_name(field.names[0])) {
			say(g, "%s :: %s", plain_name(field.names[0]), without_dollars(text_of_code(id.specialization)) if id.specialization != nil else "int")
		}
		if written.type.params != nil do for field in written.type.params.list do for param in field.names {
			name := plain_name(param)
			if field.type == nil && name != "" {
				if enumeration, _ := enum_default(field.default_value); enumeration != nil {
					selector := strip_parens(field.default_value).derived_expr.(^ast.Selector_Expr)
					ok &&= make_param(g, name, text_of_code(selector.expr), false, 0)
					append(&names, name)
					append(&quoted_names, fmt.aprintf("%q", name))
					continue
				}
			}
			if type_of_types(field) != nil {
				append(&names, name)
				append(&quoted_names, "") // nobody has to be told which type it is
				continue
			}
			if _, is_poly := param.derived_expr.(^ast.Poly_Type); is_poly || name == "" || field.type == nil {
				ok = cant_run(g, "a polymorphic parameter")
				continue
			}
			type := field.type
			_, is_unsupported := type.derived_expr.(^ast.Ellipsis)
			text := without_dollars(text_of_code(type))
			if poly, is_poly := type.derived_expr.(^ast.Poly_Type); is_poly do text = poly.type.name
			if is_unsupported do ok = cant_run(g, "a variadic parameter")
			procedure, is_procedure := type.derived_expr.(^ast.Proc_Type)
			if constant, is_known := theorem.constants[name]; is_known do say(g, "%s: %s = %s", name, text, text_of_code(constant))
			else if is_procedure do make_procedure(g, theorem, name, text, procedure)
			else do ok &&= make_param(g, name, text, false, 0)
			append(&names, name)
			append(&quoted_names, fmt.aprintf("%q", name))
			if pointer, is_pointer := type.derived_expr.(^ast.Pointer_Type); is_pointer {
				is_container := false
				#partial switch _ in pointer.elem.derived_expr {
				case ^ast.Dynamic_Array_Type, ^ast.Map_Type: is_container = true
				}
				if is_container || theorem.changed[name] && !theorem.can_be_nil[name] do say(g, "if %s == nil do return false", name) // a variable of the caller
				if is_container do append(&g.env, Code_Name{name = name, code = fmt.aprintf("%s^", name)})
			}
		}
	} else {
		for name, i in theorem.lemma.params do if i < len(theorem.lemma.types) {
			type := theorem.lemma.types[i]
			if type.is_procedure || type.name == "" do ok = cant_run(g, "a lemma about any procedure")
			text := code_of_type_name(type, nil)
			if text == "i128" && is_exact_type(type) do say(g, "%s := ff_exact(%v)", name, type.name == "Nat")
			else {
				ok &&= make_param(g, name, text, false, 0)
				if is_about_naturals(type) do say(g, "ff_make_natural(&%s)", name)
			}
			append(&g.env, Code_Name{name = name, code = name, is_exact = is_exact_type(type), type = type})
			append(&names, name)
			append(&quoted_names, fmt.aprintf("%q", name))
		}
	}
	arguments := strings.join(names[:], ", ")
	if written != nil do for variable in theorem.variables {
		name := without_marks(odin_name(variable))
		if slice.contains(names[:], name) do ok = cant_run(g, fmt.aprintf("the package variable '%s', which has another name here", name))
		say(g, "%s = {{}}\nff_make%s(&%s)", name, "_map" if is_map_type(type_of_variable(verifier.variables[variable])) else "", name)
		append(&names, name)
		append(&quoted_names, fmt.aprintf("%q", without_marks(variable)))
	}
	#reverse for name, i in quoted_names do if name == "" {
		ordered_remove(&names, i)
		ordered_remove(&quoted_names, i)
	}
	for ghost in verifier.ghosts {
		is_used := false
		for clause in clauses_of(theorem) do is_used ||= clause.prop != nil && mentions(clause.prop, ghost.name)
		if is_exact_type(ghost.type) && is_used do say(g, "%s = ff_exact(%v)", ghost.name, ghost.type.name == "Nat")
		else do say(g, "%s = {{}}\n%s", ghost.name, fmt.tprintf("ff_make(&%s)", ghost.name) if is_used else "")
		if is_used {
			append(&names, ghost.name)
			append(&quoted_names, fmt.aprintf("%q", ghost.name))
		}
		append(&g.env, Code_Name{name = ghost.name, code = ghost.name, is_exact = is_exact_type(ghost.type), type = ghost.type})
	}
	say(g, "ff.quiet, ff.is_lost = 1, false")
	write_fits(g, theorem, names[:])
	require :: proc(g: ^Generator, condition: string) { say(g, "if !(%s) || ff.is_lost do return false", condition) }
	if written != nil {
		for param in theorem.params do if has_type_invariant(param.type) {
			for other in g.pieces do if other.is_off && other.kind == .Pred && other.what == param.type.record.declared_name do ok = cant_run(g, fmt.aprintf("the invariant of %s: %s", name_in_file(other.what), other.why))
			require(g, fmt.tprintf("%s(%s)", name_of_type_invariant(param.type), param.name))
		}
		for clause in theorem.spec.clauses do if clause.type == .Requires && !clause.is_off && !says_disjoint(clause) {
			g.in_requires = true
			condition, is_there := code_of_node(g, clause.prop)
			g.in_requires = false
			if !is_there {
				ok = false
				break
			}
			require(g, condition)
		}
	}
	if !ok {
		switch_off(g, piece, g.why)
		g.why = ""
		return
	}
	say(g, "ff.quiet, ff.is_in_input = 0, false")
	for name in integers {
		append(&names, fmt.aprintf("typeid_of(%s)", name))
		append(&quoted_names, fmt.aprintf("%q", name))
	}
	say(g, "ff_told_input({{%s}}%s%s)", strings.join(quoted_names[:], ", "), ", " if len(names) > 0 else "", strings.join(names[:], ", "))
	if written != nil {
		call = text_of_code(value_decl.names[0])
		say(g, "%s(%s)", fmt.tprintf("_ = %s", call) if written.type.results != nil && len(written.type.results.list) == 1 && len(written.type.results.list[0].names) <= 1 else call, arguments)
	} else {
		say(g, "ff.owner = %d", piece)
		strings.write_string(&b, code_of_lemma(g, theorem))
	}
	say(g, "return true\n}}")
	if written != nil {
		add_edit(g, value_decl.end.offset, strings.to_string(b), piece)
	} else do write_extra(g, piece, strings.to_string(b))
}

// What a requires says with '==' about a length or a number doesn't have to be found by chance.
write_fits :: proc(g: ^Generator, theorem: ^Theorem, names: []string) {
	parts: [dynamic]^Ast_Node
	lemma := theorem.lemma
	if lemma != nil && lemma.body.id == .Implies do append(&parts, ..conjuncts_of_node(first(lemma.body)))
	if lemma == nil do for clause in theorem.spec.clauses do if clause.type == .Requires && !clause.is_off do append(&parts, ..conjuncts_of_node(clause.prop))
	can_fit :: proc(theorem: ^Theorem, name: string, is_length: bool) -> bool {
		NUMBERS :: bit_set[Kind]{.Int, .Sized, .Real}
		for param in theorem.params do if param.name == name do return param.type.kind == .Slice if is_length else param.type.kind in NUMBERS
		if theorem.lemma != nil do for type, i in theorem.lemma.types do if theorem.lemma.params[i] == name {
			basic := basic_type(type.name)
			return type.is_slice if is_length else is_just_a_name(type) && basic != nil && basic.kind in NUMBERS
		}
		return false
	}
	for part in parts {
		if part.id != .Eq do continue
		for side in ([2][2]^Ast_Node{{first(part), last(part)}, {last(part), first(part)}}) {
			place, value := side[0], side[1]
			is_length := place.type == .Func && place.text == "len" && len(place.children) == 1
			if is_length do place = first(place)
			if place.type != .Ident || !slice.contains(names, place.text) || mentions(value, place.text) do continue
			if !can_fit(theorem, place.text, is_length) do continue
			text, ok := code_of_node(g, value)
			g.why = ""
			if !ok do continue
			if value.id == .None && value.type == .Float do text = fmt.aprintf("f64(%s)", text) // 1e20 could be an integer too
			known := find_code_name(g, place.text)
			say(g, "ff_fit(&%s, %s)", known.code if known != nil else place.text, text)
			break
		}
	}
}

// One of the package or nil, or a < b
make_procedure :: proc(g: ^Generator, theorem: ^Theorem, name, text: string, type: ^ast.Proc_Type) {
	say(g, "%s: %s", name, text)
	compared: [dynamic]string
	if type.params != nil do for field in type.params.list do for _ in 0..<max(len(field.names), 1) do append(&compared, without_dollars(text_of_code(field.type)))
	can_compare := len(compared) == 2 && compared[0] == compared[1] && type.results != nil && len(type.results.list) == 1 && plain_name(type.results.list[0].type) == "bool"
	has_to_compare := false // nothing looks if 'is_strict_weak_order' is true, see code_of_call()
	for clause in clauses_of(theorem) do for node in nodes_in(clause.prop) do has_to_compare ||= is_call(node) && node.text == "is_strict_weak_order"
	if !can_compare || !has_to_compare do say(g, "ff_make(&%s)", name)
	if can_compare do say(g, "%s%s = proc(a, b: %s) -> bool {{ return a < b }}", "" if has_to_compare else "if ff_choose(2) == 0 do ", name, compared[0])
	for param in theorem.params do if param.name == name do if never, _ := is_never_nil(theorem, param); never do say(g, "if %s == nil do return false", name)
}

code_of_lemma :: proc(g: ^Generator, theorem: ^Theorem) -> string {
	b: strings.Builder
	outer := g.b
	g.b = &b
	defer g.b = outer
	says := theorem.lemma.body
	if says.id == .Implies {
		say(g, "ff.quiet, ff.is_lost = 1, false")
		condition, ok := code_of_node(g, first(says))
		if !ok do return ""
		say(g, "if !(%s) || ff.is_lost do return false\nff.quiet = 0", condition)
		says = last(says)
	}
	for node in conjuncts_of_node(says) do strings.write_string(&b, code_of_check(g, node, node.line, {kind = .Lemma}))
	return strings.to_string(b)
}

name_of_type_invariant :: proc(type: ^Type) -> string { return fmt.aprintf("ff_invariant_%s", odin_name(name_in_file(type.record.declared_name))) }

write_type_invariants :: proc(g: ^Generator) {
	done: [dynamic]string
	for &record in types_in_arena() do if record.kind == .Record && has_type_invariant(&record) { // or only what is in it has one
		type_name := record.record.declared_name
		if slice.contains(done[:], type_name) do continue
		append(&done, type_name)
		piece := add_piece(g, {kind = .Pred, what = type_name})
		if g.pieces[piece].is_off do continue
		b: strings.Builder
		g.b = &b
		g.theorem = new(Theorem)
		clear(&g.env)
		append(&g.env, Code_Name{name = "it", code = "it"})
		for field in record.record.fields do append(&g.env, Code_Name{name = field.name, code = fmt.aprintf("it.%s", field.name)})
		say(g, "ff_invariant_%s :: proc(it: $T%s) -> bool {{", odin_name(name_in_file(type_name)), fmt.tprintf("/%s", odin_name(type_name)))
		ok := true
		for invariant in verifier.type_invariants do if invariant.name == type_name do for clause in invariant.clauses {
			condition, is_there := code_of_node(g, clause.prop)
			ok &&= is_there
			say(g, "if !(%s) do return false", condition)
		}
		for field in record.record.fields do if has_type_invariant(field.type) do say(g, "if !%s(it.%s) do return false", name_of_type_invariant(field.type), field.name)
		say(g, "return true\n}}")
		if ok do write_extra(g, piece, strings.to_string(b))
		else do switch_off(g, piece, g.why)
		g.why = ""
	}
}

write_types :: proc(g: ^Generator) {
	for type in verifier.types {
		piece := add_piece(g, {kind = .Pred, what = type.name, line = type.place.line})
		if g.pieces[piece].is_off do continue
		if type.is_alias do write_extra(g, piece, fmt.aprintf("%s :: %s\n", odin_name(type.name), code_of_type_name(type.alias, nil)))
		else if type.in_odin != nil && type.text != "" {
			text := type.text
			#reverse for field, i in type.fields {
				if i + 1 < len(type.fields) && type.fields[i+1].from == field.from do continue // as in 'a, b: Nat'
				inside := fmt.tprintf("ff_Box(%s)", field.type) if is_boxed(type, field) else field.type
				text = fmt.aprintf("%s%s%s%s", text[:field.from], inside, ` "natural"` if has_word(field.type, "Nat") else "", text[field.to:])
			}
			write_extra(g, piece, fmt.aprintf("%s\n", without_exact_types(text)))
		}
	}
}

// A type in the clauses can have itself in it, but not one in Odin. There it is behind a pointer that nobody sees.
is_boxed :: proc(type: Type_Decl, field: Written_Field) -> bool {
	parts_of_type :: proc(name: string) -> []string {
		found: [dynamic]string
		add :: proc(found: ^[dynamic]string, type: ^ast.Expr) {
			#partial switch t in strip_parens(type).derived_expr {
			case ^ast.Ident: append(found, t.name)
			case ^ast.Array_Type: if t.len != nil do add(found, t.elem)
			case ^ast.Call_Expr:
				add(found, t.expr)
				for arg in t.args do add(found, arg)
			}
		}
		if value := find_declaration(name); value != nil && value.pos.file == IN_CLAUSE do #partial switch t in value.derived_expr {
		case ^ast.Struct_Type: for part in t.fields.list do add(&found, part.type)
		case ^ast.Union_Type: for part in t.variants do add(&found, part)
		}
		return found[:]
	}
	base := field.type[:strings.index_byte(field.type, '(')] if strings.contains(field.type, "(") else field.type
	around: [dynamic]string
	append(&around, base)
	for i := 0; i < len(around); i += 1 {
		if around[i] == type.name do return true
		for part in parts_of_type(around[i]) do add_once(&around, part)
	}
	return false
}

is_box_somewhere :: proc(name: string) -> bool {
	for type in verifier.types do for field in type.fields do if field.name == name && is_boxed(type, field) do return true
	return false
}

without_exact_types :: proc(text: string) -> string {
	text := with_word(with_word(text, "Nat", "i128"), "Zahl", "i128")
	for name in ([]string{"Real", EXACT_COMPLEX}) do if is_exact_name(name) do text = with_word(text, name, fmt.tprintf("FF_%s", name))
	return text
}

has_word :: proc(text, word: string) -> bool { return with_word(text, word, "") != text }

with_word :: proc(text, word, new: string) -> string {
	b: strings.Builder
	for i := 0; i < len(text); {
		end := i + len(word)
		is_it := end <= len(text) && text[i:end] == word && (i == 0 || !is_part_of_name(text[i-1])) && (end == len(text) || !is_part_of_name(text[end]))
		strings.write_string(&b, new if is_it else text[i:i+1])
		i = end if is_it else i + 1
	}
	return strings.to_string(b)
}

// ff_make only takes numbers that aren't negative then.
is_about_naturals :: proc(type: Type_Name) -> bool {
	for argument in type.arguments do if is_about_naturals(argument) do return true
	return type.inside != nil && is_about_naturals(type.inside^) || type.name == "Nat"
}
