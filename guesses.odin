package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "z3"

/*
What could be true in every round of a loop? Every schema in here looks for one kind of answer, and none of them has to be right: what isn't true is
taken away again by a proof, see use_candidates(). What they mean is in schemas.odin, and 1prover -audit:strategies says how useful they are.

To add one, give it a name and a meaning there, write a procedure that sets g.schema and calls guess(), and add it to GUESSES.
*/

// The first one of two equal guesses counts, so the order says who gets the credit.
@(rodata)
GUESSES := [?]proc(g: ^Guesses){
	guess_from_clauses, guess_from_outer_loops, guess_unchanged, guess_ideas, guess_about_types, guess_about_numbers,
	guess_so_far, guess_kept_element, guess_passed, guess_cut_off, guess_counted, guess_written, guess_returned,
	guess_same_factor, guess_requires_for_rest, guess_both_ends, guess_same_answer, guess_right_for_rest, guess_calls,
	guess_taken_apart, guess_rest_of_list, guess_in_progress, guess_same_difference, guess_from_condition, guess_rest_of_set,
}

// Most of them are clauses that somebody could have written, only that at(..., #loop) is what it was before the loop.
Loop_Candidate :: struct {
	candidate: int,
	clause: ^Ast_Node,
	returned: Returned_After,
	is_eventual: bool, // the result in it is what will be returned at the end
	record, walker: string,
	memory: Memory_Guess,
}

Guesses :: struct {
	found: [dynamic]Loop_Candidate,
	schema: Schema,
	loop: Loop,
	changes: Changes,
	state: ^State,
	line: int,
	is_range: bool,
	walks: []Walk,
	returned: Returned_After,
	changed: [dynamic]Binding, // variables
	numbers: [dynamic]string, // and what is a number in them
}

candidates_for :: proc(loop: Loop, changes: Changes, state: ^State, is_range: bool) -> []Loop_Candidate {
	verifier.loops += 1
	g := Guesses{state = state, line = loop.statement.pos.line, loop = loop, changes = changes, is_range = is_range, walks = walks_of(loop, changes, state, is_range), returned = returned_after(loop.statement)}
	if !g.returned.is_known do #reverse for target in verifier.jump_targets do if target.kind == .Loop && target.returned.is_known {
		g.returned = target.returned
		break
	}
	add_number :: proc(g: ^Guesses, name: string) { if len(g.numbers) < 5 do append(&g.numbers, name) }
	for binding, i in state.env[:len(state.env) - (2 if is_range else 0)] do if changes.names[binding.name] && lookup_position(state.env[:], binding.name) == i do append(&g.changed, binding)
	for binding in g.changed {
		if binding.value.type != nil && is_integer_type(binding.value.type) do add_number(&g, binding.name)
		if changes.lengths[binding.name] && binding.value.kind == .Slice do add_number(&g, fmt.tprintf("len(%s)", binding.name))
	}
	for binding in g.changed do if binding.value.kind == .Record {
		for field in binding.value.record.fields do if is_integer_type(field.type) && (changes.is_whole[binding.name] || changes.fields[fmt.tprintf("%s.%s", binding.name, field.name)]) do add_number(&g, fmt.tprintf("%s.%s", binding.name, field.name))
	}
	for find_guesses in GUESSES do find_guesses(&g)
	guess_memory(&g)
	return g.found[:]
}

// What was added to x since the loop began
change :: proc(x: string) -> string { return fmt.tprintf("(Zahl(%s) - at(%s, #loop))", x, x) }

guess_node :: proc(g: ^Guesses, clause: ^Ast_Node, text: string, returned := Returned_After{}) {
	if add_clause(g, {clause = clause, returned = returned}, text) do verifier.candidates[len(verifier.candidates)-1].is_guess = true
}

guess :: proc(g: ^Guesses, clause: string, text := "") { guess_node(g, clause_from(g.state, g.line, clause), text if text != "" else clause) }

guess_from_clauses :: proc(g: ^Guesses) {
	for clause in verifier.theorem.spec.clauses do if clause.type == .Ensures || clause.type == .Requires && !says_disjoint(clause) {
		for part in conjuncts_of_node(clause.prop) do add_part(g, part)
	}
}

guess_from_outer_loops :: proc(g: ^Guesses) {
	g.schema = .Outer_Invariant
	for other in find_loops(verifier.theorem.lit.body) do if other.pos.offset < g.loop.statement.pos.offset && g.loop.statement.end.offset <= other.end.offset {
		for clause in verifier.theorem.loops[other.pos.offset].clauses do if clause.type == .Invariant && !clause.is_off do for part in conjuncts_of_node(clause.prop) {
			is_about_change := false
			for changed in ([]map[string]bool{g.changes.names, g.changes.elements, g.changes.lengths}) do for name in changed do is_about_change ||= changed[name] && mentions(part, name)
			if is_about_change do guess_node(g, part, text_of_new_node(part))
		}
	}
}

guess_unchanged :: proc(g: ^Guesses) {
	g.schema = .Rest_Unchanged
	// c->step(3) can change everything in c, but the numbers are what it changes most of the time.
	for binding in g.changed do if binding.value.kind == .Record && g.changes.is_whole[binding.name] {
		for field in binding.value.record.fields do if field.type.kind in (bit_set[Kind]{.Procedure, .Bool, .Enum, .Pointer, .String}) {
			name := fmt.tprintf("%s.%s", binding.name, field.name)
			guess(g, fmt.tprintf("%s == at(%s, #loop)", name, name), fmt.tprintf("%s is the same as before the loop", name))
		}
	}
	for walk in g.walks do for binding, i in g.state.env do if g.changes.elements[binding.name] && binding.value.kind == .Slice && lookup_position(g.state.env[:], binding.name) == i {
		a, part := binding.name, fmt.tprintf("%s..<len(%s)" if walk.goes_up else "0..=%s%s", walk.index, binding.name if walk.goes_up else "")
		clause := clause_from(g.state, g.line, fmt.tprintf("forall #same in %s :: %s[#same] == %s", part, a, fmt.tprintf("old(%s[#same])" if i < len(verifier.theorem.params) else "at(%s[#same], #loop)", a)))
		add_clause(g, {clause = clause}, fmt.tprintf("%s is unchanged %s %s", a, "from" if walk.goes_up else "up to", walk.index))
	}
}

guess_ideas :: proc(g: ^Guesses) {
	g.schema = .Idea
	for idea in verifier.collected.chosen do if idea.loop == g.loop.statement.pos.offset do guess_node(g, idea.node, idea.text)
	if switched_off == {} do for kept in verifier.theorem.how.invariants do if kept.loop == verifier.loops do guess(g, kept.text) // one that was an idea the last time
}

guess_about_types :: proc(g: ^Guesses) {
	for binding in g.changed do if binding.value.kind == .Record && has_type_invariant(binding.value.type) {
		append(&g.found, Loop_Candidate{candidate = add_candidate(fmt.tprintf("%s keeps the invariants of its type", binding.name), g.line), record = binding.name})
	}
	// for child := node.first; child != nil; child = child.next do f(child) comes to an end, because each child is a part of the node
	if verifier.theorem.runs[verifier.theorem] do for binding in g.changed do if is_inductive(binding.value.type) && !comes_from_call(g.loop.body, binding.name) {
		append(&g.found, Loop_Candidate{candidate = add_candidate(fmt.tprintf("%s is a part of what it was before the loop", binding.name), g.line), walker = binding.name})
	}
}

// Two numbers of different types can only be compared as exact ones, like an int with an index that is a u8.
guess_ordered :: proc(g: ^Guesses, low, high: string) {
	text := fmt.tprintf("%s <= %s", low, high)
	guess(g, text)
	for known in g.found do if verifier.candidates[known.candidate].text == text do return
	guess(g, fmt.tprintf("Zahl(%s) <= Zahl(%s)", low, high))
}

guess_about_numbers :: proc(g: ^Guesses) {
	for x in g.numbers {
		if x != g.loop.header.name {
			g.schema = .One_Way
			guess(g, fmt.tprintf("at(%s, #loop) <= %s", x, x), fmt.tprintf("%s isn't less than before the loop", x))
			guess(g, fmt.tprintf("%s <= at(%s, #loop)", x, x), fmt.tprintf("%s isn't greater than before the loop", x))
		}
		for walk in g.walks do if x != walk.index do for sign in ([2]string{"-", "+"}) {
			g.schema = .In_Step
			step := largest_step(g.loop.body, x)
			guess(g, fmt.tprintf("%s %s %s == 0", change(x), sign, change(walk.index)), fmt.tprintf("%s changes like %s%s", x, "-" if sign == "+" else "", walk.index))
			if step > 1 do guess(g, fmt.tprintf("%s %s %d * %s == 0", change(x), sign, step, change(walk.index)), fmt.tprintf("%s changes like %s%d * %s", x, "-" if sign == "+" else "", step, walk.index))
			g.schema = .Not_Faster
			is_most := (sign == "-") == walk.goes_up
			guess(g, fmt.tprintf("%s %s %d * %s %s 0", change(x), sign, step, change(walk.index), "<=" if is_most else ">="), fmt.tprintf("%s %s by at most %s", x, "grows" if is_most else "shrinks", fmt.tprintf("%d in a round", step) if walk.index == "#index" else fmt.tprintf("%d times as much as %s", step, walk.index) if step > 1 else fmt.tprintf("as much as %s", walk.index)))
		}
		g.schema = .Ghost_Sum
		if find_ghost(g.state.env[:], x) != nil do for y in g.numbers do if x != y do for sign in ([2]string{"+", "-"}) {
			total := fmt.tprintf("(%s %s %s)", change(x), sign, change(y))
			guess(g, fmt.tprintf("%s == 0", total), fmt.tprintf("%s %s %s stays the same", x, sign, y))
			for walk in g.walks do if x != walk.index && y != walk.index do for step in ([2]string{"-", "+"}) {
				guess(g, fmt.tprintf("%s %s %s == 0", total, step, change(walk.index)), fmt.tprintf("%s %s %s changes like %s%s", x, sign, y, "-" if step == "+" else "", walk.index))
			}
		}
		g.schema = .Multiple
		if step := step_of(g.loop, x); step != "" do guess(g, fmt.tprintf("%s != 0 && %s %% %s == 0", step, x, step))
		g.schema = .Ordered
		for y in g.numbers do if x != y do guess_ordered(g, x, y)
		if g.is_range && g.loop.index != "" {
			guess_ordered(g, x, g.loop.index)
			guess_ordered(g, g.loop.index, x)
		}
	}
}

// The largest number that is written where x or x.y changes, in x.y += 3 or in add_to(&x, 3)
largest_step :: proc(body: ^ast.Stmt, name: string) -> i64 {
	step: i64 = 1
	look_into :: proc(values: []^ast.Expr, step: ^i64) {
		for value in values do for lit in find_all(value, ^ast.Basic_Lit) do if lit.tok.kind == .Integer {
			if n, is_known := known_number(constant(lit).ast); is_known && n <= MOST_STEPS do step^ = max(step^, n)
		}
	}
	variable := name[:strings.index_byte(name, '.')] if strings.contains_rune(name, '.') else name
	for assignment in find_all(body, ^ast.Assign_Stmt) do for target in assignment.lhs do if code_of(target) == name do look_into(assignment.rhs, &step)
	for call in find_all(body, ^ast.Call_Expr) do for arg in call.args do if root_name(arg) == variable do look_into(call.args, &step)
	return step
}

step_of :: proc(loop: Loop, name: string) -> string {
	if loop.post == nil do return ""
	post, is_assignment := loop.post.derived_stmt.(^ast.Assign_Stmt)
	if !is_assignment || post.op.kind != .Add_Eq || plain_name(post.lhs[0]) != name do return ""
	return plain_name(post.rhs[0])
}

guess_so_far :: proc(g: ^Guesses) {
	MOST_FLAGS :: 3
	flags: [dynamic]^Ast_Node
	for binding in g.changed do if len(flags) < MOST_FLAGS {
		name := make_node(.Ident, g.line, binding.name)
		if binding.value.kind == .Bool do append(&flags, name)
		if binding.value.kind == .Union {
			append(&flags, join_nodes(.Neq, name, make_node(.Ident, g.line, "nil")))
			for walk in g.walks do guess(g, fmt.tprintf("(%s != nil) == (%s != 0)", binding.name, walk.index))
		}
	}
	for walk in g.walks do for clause in clauses_with(.Ensures) {
		for part in outer_quantifiers_in(with_bodies_of_preds(clause.prop)) do if so_far := for_what_is_done(part, walk, g.state); so_far != nil {
			g.schema = .Quantifier_So_Far
			text := fmt.tprintf("%s, so far", text_of_node(part))
			guess_node(g, so_far, text)
			guess_node(g, opposite_of(so_far), fmt.tprintf("not %s", text))
			for flag in flags do guess_node(g, join_nodes(.Eq, flag, so_far), fmt.tprintf("(%s) == %s", text_of_node(flag), text))
		}
		if outer := outer_walk(); outer != nil do for part in outer_quantifiers_in(with_bodies_of_preds(clause.prop)) {
			g.schema = .One_More_Round
			if one_more := for_one_more_round(part, outer^, walk, g.state); one_more != nil do guess_node(g, one_more, fmt.tprintf("%s, one more round so far", text_of_node(part)))
		}
	}
}

outer_quantifiers_in :: proc(node: ^Ast_Node) -> []^Ast_Node {
	add :: proc(found: ^[dynamic]^Ast_Node, node: ^Ast_Node) {
		if node.type == .Forall || node.type == .Exists do append(found, node)
		else do for child in node.children do add(found, child)
	}
	found: [dynamic]^Ast_Node
	add(&found, node)
	return found[:]
}

/*
A forall or an exists only about what the loop has seen so far. That is easy for one loop: with a k < len(a) in there, also k < i.
Inside of another loop it is everything from the rounds before, and a part of this one:

	for y in 0..<h { for x in 0..<w { ... } }		row < h && column < w		row < h && column < w && (row < y || row == y && column < x)
*/
for_what_is_done :: proc(node: ^Ast_Node, walk: Walk, state: ^State) -> ^Ast_Node {
	Place :: struct {
		comparison, value: ^Ast_Node,
		times: i64, // k < 2 * len(a) is k < 2 * i
	}
	if walk.over_map != "" do return with_seen(node, walk.over_map)
	be_quiet()
	outer := outer_walk()
	node := without_names(node, {walk.index, outer.index if outer != nil else ""})
	scope := scope_of(state)
	scope.result = result_after(walk.returned, state) or_else nil
	places_for :: proc(node: ^Ast_Node, walk: Walk, scope: ^Scope, state: ^State) -> []Place {
		places: [dynamic]Place
		for part in nodes_in(node) {
			if len(part.children) != 2 do continue
			low, high := first(part), part.children[1]
			#partial switch part.id {
			case .Less, .Leq:
			case .Gtr, .Geq: low, high = high, low
			case: continue
			}
			end, value := high if walk.goes_up else low, low if walk.goes_up else high
			number := evaluate_node(end, scope) or_continue
			if _, is_known := evaluate_node(value, scope); is_known do continue
			if _, is_near := steps_from_end(number.ast, walk, state); is_near do append(&places, Place{part, value, 1})
			else if times := times_of_end(number.ast, walk); times != 0 do append(&places, Place{part, value, times})
		}
		return places[:]
	}
	is_before :: proc(place: Place, walk: Walk) -> ^Ast_Node {
		index := make_node(.Ident, place.value.line, walk.index)
		return join_nodes(.Less if walk.goes_up else .Gtr, place.value, index if place.times == 1 else join_nodes(.Times, make_node(.Int, index.line, fmt.tprintf("%d", place.times)), index))
	}
	with_more :: proc(node, place, more: ^Ast_Node) -> ^Ast_Node {
		if node == place do return join_nodes(.And, node, more)
		copied := copy_node(node)
		for &child in copied.children do child = with_more(child, place, more)
		return copied
	}
	places := places_for(node, walk, &scope, state)
	best, best_points := [2]Place{}, -1
	if outer != nil do for first in places_for(node, outer^, &scope, state) {
		inner := scope
		if index := lookup(state.env[:], outer.index); index != nil && first.value.type == .Ident {
			bound := slice.clone_to_dynamic(scope.bound[:])
			append(&bound, Binding{name = first.value.text, value = index.value})
			inner.bound = bound
		}
		for second in places_for(node, walk, &inner, state) do if first.comparison != second.comparison {
			points := int(first.value.text == fmt.tprintf("#%s", outer.index)) + int(second.value.text == fmt.tprintf("#%s", walk.index))
			if points > best_points do best, best_points = {first, second}, points
		}
	}
	if best_points < 0 && len(places) == 0 do return nil
	if best_points < 0 {
		place := places[0]
		#reverse for other in places do if other.value.text == fmt.tprintf("#%s", walk.index) do place = other
		return with_more(node, place.comparison, is_before(place, walk))
	}
	same := join_nodes(.Eq, best[0].value, make_node(.Ident, node.line, outer.index))
	return with_more(node, best[1].comparison, join_nodes(.Or, is_before(best[0], outer^), join_nodes(.And, same, is_before(best[1], walk))))
}

steps_between :: proc(a, b: Term) -> (steps: i64, ok: bool) {
	usual :: proc(a: Term) -> Term { // if nothing overflows, and that is the last part of each 'if' in there
		length, swaps := calculated_length(a), Swaps{}
		for part in subterms(length) {
			if is_operation(part, z3.OP_ITE) do swap(&swaps, part, argument(part, 2))
			else if is_app_of(part, encodings.limits[type_length]) do swap(&swaps, part, argument(part, 0))
		}
		return swapped(length, swaps) if len(swaps.from) > 0 else length
	}
	return known_number(simplified(sub(usual(a), usual(b))))
}

steps_from_end :: proc(value: Term, walk: Walk, state: ^State) -> (steps: i64, ok: bool) {
	for same in equal_by_requires(value, state) do for end in walk.ends {
		if steps, ok = steps_between(same, end); ok do return steps, abs(steps) <= 2
	}
	return
}

// 2 for 2 * len(a), if the loop goes to len(a)
times_of_end :: proc(value: Term, walk: Walk) -> i64 {
	for times in i64(2)..=4 do for end in walk.ends do if n, ok := steps_between(value, multiply(int_const(times), end)); ok && n == 0 do return times
	return 0
}

has_two_variables :: proc(node: ^Ast_Node) -> bool {
	for part in nodes_in(node) do if (part.type == .Forall || part.type == .Exists) && len(part.children) > 2 do return true
	return false
}

has_exists :: proc(node: ^Ast_Node) -> bool { return has_node(node, .Exists) }

without_names :: proc(node: ^Ast_Node, names: []string) -> ^Ast_Node {
	names := names
	return rewritten(node, &names, proc(names: ^[]string, node: ^Ast_Node) -> bool {
		if (node.type == .Var || node.type == .Ident) && slice.contains(names^, node.text) do node.text = fmt.aprintf("#%s", node.text)
		return false
	})
}

outer_walk :: proc() -> ^Walk {
	#reverse for target in verifier.jump_targets do if target.kind == .Loop && len(target.walks) > 0 do return &target.walks[0]
	return nil
}

for_one_more_round :: proc(node: ^Ast_Node, outer, walk: Walk, state: ^State) -> ^Ast_Node {
	outer := outer
	node := without_names(node, {walk.index, outer.index})
	before := in_recursive_calls(node, outer, state)
	if before == nil do before = for_the_part_that_is_done(node, outer, state)
	if before == nil || outer.is_included do return nil
	index := outer.index
	after := rewritten(before, &index, proc(index: ^string, node: ^Ast_Node) -> bool {
		if node.type != .Ident || node.id != .None || node.text != index^ do return false
		node^ = join_nodes(.Plus, new_clone(node^), make_node(.Int, node.line, "1"))^
		return true
	})
	if node.type != .Forall || first(node).type_name.name != IN_RANGE do return nil
	only_where :: proc(node, condition: ^Ast_Node) -> ^Ast_Node {
		copied := copy_node(node)
		copied.children[len(copied.children)-1] = join_nodes(.Implies, condition, last(node))
		return copied
	}
	is_done := join_nodes(.Less if walk.goes_up else .Gtr, make_node(.Ident, node.line, first(node).text), make_node(.Ident, node.line, walk.index))
	return join_nodes(.And, only_where(after, is_done), only_where(before, opposite_of(is_done)))
}

guess_kept_element :: proc(g: ^Guesses) {
	g.schema = .Kept_Element
	for declared in find_all(verifier.theorem.lit.body, ^ast.Value_Decl) {
		if !declared.is_mutable || declared.pos.offset >= g.loop.statement.pos.offset || len(declared.names) != len(declared.values) do continue
		for value, i in declared.values {
			name := plain_name(declared.names[i])
			is_about_change := false
			for ident in find_all(value, ^ast.Ident) do is_about_change ||= g.changes.names[ident.name]
			if is_about_change && !g.changes.names[name] && name != plain_name(value) && lookup(g.state.env[:], name) != nil do guess(g, fmt.tprintf("%s == %s", name, code_of(value)))
		}
	}
}

guess_passed :: proc(g: ^Guesses) {
	g.schema = .Passed
	// If we leave on a match, every element we passed may have missed it.
	if g.is_range && g.loop.elements != "" do for condition in ways_out(g.loop) {
		guess_for_passed(g, g.loop, g.loop.index, true, "", fmt.tprintf("!(%s)", code_of(condition)))
	}
	for scan in scans_in(g.loop) {
		if !g.changes.names[scan.index] || lookup(g.state.env[:], scan.index) == nil do continue
		i := scan.index
		guess_for_passed(g, g.loop, i, scan.goes_up, "", code_of(scan.condition))
	}
}

Scan :: struct {
	index: string,
	goes_up: bool,
	condition: ^ast.Expr,
}

scans_in :: proc(loop: Loop) -> []Scan {
	add :: proc(scans: ^[dynamic]Scan, condition: ^ast.Expr, body, post: ^ast.Stmt) {
		if condition == nil do return
		for part in conjuncts_of(condition) do for index in find_all(part, ^ast.Index_Expr) {
			for name in find_all(index.index, ^ast.Ident) {
				goes_up, goes_down := false, false
				for statement in ([2]^ast.Stmt{body, post}) do if statement != nil do for step in find_all(statement, ^ast.Assign_Stmt) do if plain_name(step.lhs[0]) == name.name {
					goes_up ||= step.op.kind == .Add_Eq
					goes_down ||= step.op.kind == .Sub_Eq
				}
				if goes_up != goes_down do append(scans, Scan{name.name, goes_up, part})
			}
		}
	}
	scans: [dynamic]Scan
	add(&scans, loop.condition, loop.body, loop.post)
	for inner in find_all(loop.body, ^ast.For_Stmt) do add(&scans, inner.cond, inner.body, inner.post)
	return scans[:]
}

// What is right for every place that the loop has passed. In 'left' that place is #here, in 'right' it is the index, as in the code.
guess_for_passed :: proc(g: ^Guesses, loop: Loop, index: string, goes_up: bool, left, right: string) {
	Search :: struct { index, element: string, here, element_here: ^Ast_Node }
	node := clause_from(g.state, g.line, right)
	clause := clause_from(g.state, g.line, fmt.tprintf("forall #here in %s :: %s true", fmt.tprintf("at(%s, #loop)..<%s" if goes_up else "%s + 1..=at(%s, #loop)", index, index), left))
	if node == nil || clause == nil do return
	elements := loop.elements
	if range, is_range := loop.statement.derived_stmt.(^ast.Range_Stmt); elements == "" && is_range && is_field(range.expr) do elements = code_of(range.expr)
	search := Search{index, loop.element, make_node(.Ident, g.line, "#here"), clause_from(g.state, g.line, fmt.tprintf("%s[#here]", elements))}
	node = rewritten(node, &search, proc(search: ^Search, node: ^Ast_Node) -> bool {
		if node.type != .Ident || node.text != search.index && (node.text != search.element || search.element_here == nil) do return false
		node^ = search.here^ if node.text == search.index else search.element_here^
		return true
	})
	in_range := last(clause)
	if left == "" do in_range.children[1] = node
	else do last(in_range).children[1] = node
	guess_node(g, clause, fmt.tprintf("%s%s, for what %s has passed", left, right, index))
}

guess_cut_off :: proc(g: ^Guesses) {
	g.schema = .Cut_Off
	for cut in cuts_in(g.loop.body) do guess_for_cut(g, cut, g.loop)
}

// if a[middle] < x do low = middle + 1: what is cut off is like the place where it was cut, so a[k] < x for every k below low.
Cut :: struct {
	name: string,
	place: ^ast.Expr,
	step: int,
	conditions: []Cut_Condition,
}
Cut_Condition :: struct { condition: ^ast.Expr, holds: bool }

cuts_in :: proc(body: ^ast.Stmt) -> []Cut {
	add :: proc(cuts: ^[dynamic]Cut, name: string, value: ^ast.Expr, above: []Cut_Condition) {
		value := strip_parens(value)
		if choice, is_choice := value.derived_expr.(^ast.Ternary_If_Expr); is_choice {
			add(cuts, name, choice.x, with_condition(above, choice.cond, true))
			add(cuts, name, choice.y, with_condition(above, choice.cond, false))
			return
		}
		cut := Cut{name, value, 0, above}
		if sum, is_sum := value.derived_expr.(^ast.Binary_Expr); is_sum && (sum.op.kind == .Add || sum.op.kind == .Sub) && code_of(sum.right) == "1" {
			cut.place, cut.step = sum.left, 1 if sum.op.kind == .Add else -1
		}
		if plain_name(value) != name && len(above) > 0 do append(cuts, cut)
	}
	with_condition :: proc(above: []Cut_Condition, condition: ^ast.Expr, holds: bool) -> []Cut_Condition { return slice.concatenate([][]Cut_Condition{above, {{condition, holds}}}) }
	find :: proc(cuts: ^[dynamic]Cut, statement: ^ast.Stmt, above: []Cut_Condition) {
		if statement == nil do return
		#partial switch s in statement.derived_stmt {
		case ^ast.Block_Stmt:
			above := above
			for part in s.stmts {
				find(cuts, part, above)
				if branch, is_if := part.derived_stmt.(^ast.If_Stmt); is_if && branch.else_stmt == nil && leaves_loop(branch.body) do above = with_condition(above, branch.cond, false)
			}
		case ^ast.If_Stmt:
			find(cuts, s.body, with_condition(above, s.cond, true))
			find(cuts, s.else_stmt, with_condition(above, s.cond, false))
		case ^ast.Assign_Stmt: if s.op.kind == .Eq && len(s.lhs) == len(s.rhs) do for target, i in s.lhs do if name := plain_name(target); name != "" do add(cuts, name, s.rhs[i], above)
		}
	}
	cuts: [dynamic]Cut
	find(&cuts, body, nil)
	return cuts[:]
}

guess_for_cut :: proc(g: ^Guesses, cut: Cut, loop: Loop) {
	Search :: struct { place: string, state: ^State, line: int, locals: map[string]^ast.Expr }
	search := Search{place = text_of_node(clause_from(g.state, g.line, code_of(cut.place))), state = g.state, line = g.line}
	for declared in find_all(loop.body, ^ast.Value_Decl) do if len(declared.names) == len(declared.values) do for name, i in declared.names do search.locals[plain_name(name)] = declared.values[i]
	says: ^Ast_Node
	for above in cut.conditions {
		node := clause_from(g.state, g.line, code_of(above.condition))
		if node == nil do return
		for _ in 0..<3 do node = rewritten(node, &search, proc(search: ^Search, node: ^Ast_Node) -> bool {
			if text_of_node(node) == search.place do node^ = make_node(.Ident, node.line, "#cut")^
			else if value := search.locals[node.text]; node.type == .Ident && value != nil {
				if inside := clause_from(search.state, search.line, code_of(value)); inside != nil do node^ = inside^
			} else do return false
			return true
		})
		if mentions(node, "#cut") do says = join_nodes(.And, says, node if above.holds else opposite_of(node))
	}
	if says == nil do return
	v := cut.name
	binding := lookup(g.state.env[:], v)
	if binding == nil do return
	now, before := v, fmt.tprintf("at(%s, #loop)", v)
	if binding.value.kind == .Sized do now, before = fmt.tprintf("int(%s)", now), fmt.tprintf("int(%s)", before)
	ranges := []string{fmt.tprintf("%s..<%s", before, now)} if cut.step > 0 else {fmt.tprintf("%s + 1..=%s", now, before)} if cut.step < 0 else {fmt.tprintf("%s..<%s", now, before), fmt.tprintf("%s + 1..=%s", before, now)}
	for part in ranges do if clause := clause_from(g.state, g.line, fmt.tprintf("forall #cut in %s :: true", part)); clause != nil {
		last(clause).children[1] = says
		guess_node(g, clause, fmt.tprintf("%s, for what %s has cut off%s", text_of_node(says), v, "" if part == ranges[0] else " below"))
	}
}

guess_counted :: proc(g: ^Guesses) {
	g.schema = .Counted
	if verifier.uses_count do for branch in find_all(g.loop.body, ^ast.If_Stmt) do if equality, is_binary := strip_parens(branch.cond).derived_expr.(^ast.Binary_Expr); is_binary && equality.op.kind == .Cmp_Eq {
		for sides in ([2][2]^ast.Expr{{equality.left, equality.right}, {equality.right, equality.left}}) do for walk in g.walks {
			elements := g.loop.elements if g.loop.element != "" && plain_name(sides[0]) == g.loop.element else ""
			if element, is_element := sides[0].derived_expr.(^ast.Index_Expr); is_element && plain_name(element.index) == walk.index do elements = code_of(element.expr)
			if elements == "" do continue
			for step in find_all(branch.body, ^ast.Assign_Stmt) do if step.op.kind == .Add_Eq && code_of(step.rhs[0]) == "1" {
				range := fmt.tprintf("at(%s, #loop), %s" if walk.goes_up else "%s + 1, at(%s, #loop) + 1", walk.index, walk.index)
				guess(g, fmt.tprintf("%s == count_equal(%s, %s, %s)", change(code_of(step.lhs[0])), elements, code_of(sides[1]), range), fmt.tprintf("%s counts how often %s is in %s", code_of(step.lhs[0]), code_of(sides[1]), elements))
			}
		}
	}
}

guess_written :: proc(g: ^Guesses) {
	g.schema = .Written
	if body, is_block := g.loop.body.derived_stmt.(^ast.Block_Stmt); is_block do for statement in body.stmts {
		// for x in a do append(&b, x)
		if added, is_expression := statement.derived_stmt.(^ast.Expr_Stmt); is_expression do if call, is_call := added.expr.derived_expr.(^ast.Call_Expr); is_call && built_in_called(call) == "append" && len(call.args) == 2 {
			for walk in g.walks do if b := name_behind(call.args[0]); walk.goes_up do guess_for_passed(g, g.loop, walk.index, true, fmt.tprintf("%s[at(len(%s), #loop) + (#here - at(%s, #loop))] ==", b, b, walk.index), code_of(call.args[1]))
			continue
		}
		written := statement.derived_stmt.(^ast.Assign_Stmt) or_continue
		if written.op.kind != .Eq || len(written.lhs) != len(written.rhs) do continue
		for target, i in written.lhs do for walk in g.walks {
			element := target.derived_expr.(^ast.Index_Expr) or_continue
			is_known := plain_name(element.index) == walk.index && (plain_name(element.expr) != "" || is_field(element.expr))
			for name in find_all(written.rhs[i], ^ast.Ident) do is_known &&= name.name == walk.index || !g.changes.names[name.name] && !g.changes.elements[name.name]
			if is_known do guess_for_passed(g, g.loop, walk.index, walk.goes_up, fmt.tprintf("%s[#here] ==", code_of(element.expr)), code_of(written.rhs[i]))
		}
	}
}

// s.items, and not f(x).items
is_field :: proc(expression: ^ast.Expr) -> bool {
	selector, is_selector := strip_parens(expression).derived_expr.(^ast.Selector_Expr)
	return is_selector && (plain_name(selector.expr) != "" || is_field(selector.expr))
}

guess_returned :: proc(g: ^Guesses) {
	g.schema = .Returned_So_Far
	if result := name_of_returned(g.returned); result != "" do for walk in g.walks do for clause in clauses_with(.Ensures) {
		for part in conjuncts_of_node(clause.prop) do if mentions(part, name_of_result(verifier.theorem)) && (outer_walk() != nil || has_two_variables(part)) {
			so_far := for_what_is_done(with_bodies_of_preds(part), walk, g.state)
			if so_far != nil do guess_node(g, so_far, fmt.tprintf("%s, for what is returned", text_of_new_node(so_far)), g.returned)
		}
	}
}

name_of_returned :: proc(returned: Returned_After) -> string {
	if !returned.is_known do return ""
	if returned.value == nil do return name_of_result(verifier.theorem)
	value, _ := inside_of_text(returned.value)
	return plain_name(value)
}

Returned_After :: struct {
	is_known: bool,
	value: ^ast.Expr,
}

returned_after :: proc(loop: ^ast.Stmt) -> Returned_After {
	theorem := verifier.theorem
	if !theorem.has_result do return {}
	body := theorem.lit.body.derived_stmt.(^ast.Block_Stmt)
	i, is_there := slice.linear_search(body.stmts, loop)
	if !is_there || i + 1 == len(body.stmts) do return {}
	next, is_return := body.stmts[i+1].derived_stmt.(^ast.Return_Stmt)
	if !is_return || len(next.results) > 1 do return {}
	if len(next.results) == 0 do return {is_known = has_named_results(theorem)}
	value, _ := inside_of_text(next.results[0])
	#partial switch _ in value.derived_expr {
	case ^ast.Ident, ^ast.Basic_Lit, ^ast.Implicit_Selector_Expr, ^ast.Unary_Expr: return {true, next.results[0]}
	}
	return {}
}

result_after :: proc(returned: Returned_After, state: ^State) -> (result: ^Value, ok: bool) {
	if !returned.is_known do return
	if returned.value == nil do return new_clone(named_result(verifier.theorem, state.env[:])), true
	copy := state^
	return new_clone(evaluate_returned(returned.value, &copy, verifier.theorem.result.type, false) or_return), true
}

guess_same_factor :: proc(g: ^Guesses) {
	g.schema = .Same_Factor
	for x, i in g.numbers {
		step := same_step_of(g.loop, x, g.changes)
		if step != "" do for y in g.numbers[i + 1:] do if other := same_step_of(g.loop, y, g.changes); other != "" do guess(g, fmt.tprintf("%s * %s == %s * %s", change(x), other, change(y), step))
		if step != "" do for walk in g.walks do if walk.goes_up && x != walk.index do guess(g, fmt.tprintf("%s == %s * %s", change(x), change(walk.index), step))
	}
}

// What each round adds to a variable, if that is the only change of it and always the same: x += e, or x = x - e
same_step_of :: proc(loop: Loop, name: string, changes: Changes) -> string {
	step := ""
	in_every_round := []^ast.Stmt{loop.post}
	if block := loop.body.derived_stmt.(^ast.Block_Stmt) or_else nil; block != nil do in_every_round = slice.concatenate([][]^ast.Stmt{block.stmts, in_every_round})
	for part in ([2]^ast.Stmt{loop.body, loop.post}) do if part != nil do for assignment in find_all(part, ^ast.Assign_Stmt) do for target, i in assignment.lhs do if plain_name(target) == name {
		if step != "" || !slice.contains(in_every_round, assignment) || len(assignment.lhs) != len(assignment.rhs) do return ""
		value, sign := assignment.rhs[i], "-" if assignment.op.kind == .Sub_Eq else ""
		if assignment.op.kind == .Eq {
			sum := strip_parens(value).derived_expr.(^ast.Binary_Expr) or_else nil
			if sum == nil || sum.op.kind != .Add && sum.op.kind != .Sub do return ""
			is_left := plain_name(sum.left) == name
			if !is_left && (plain_name(sum.right) != name || sum.op.kind == .Sub) do return ""
			value, sign = sum.right if is_left else sum.left, "-" if sum.op.kind == .Sub else ""
		} else if assignment.op.kind != .Add_Eq && assignment.op.kind != .Sub_Eq do return ""
		if !stays_the_same(value, changes) do return ""
		step = fmt.tprintf("%sZahl(%s)", sign, code_of(value))
	}
	return step
}

guess_requires_for_rest :: proc(g: ^Guesses) {
	g.schema = .Requires_For_Rest
	for clause in clauses_with(.Requires) do for part in conjuncts_of_node(clause.prop) do if left := for_what_is_left(part, g.loop, g.changed[:], g.state); left != nil do guess_node(g, left, text_of_new_node(left))
}

// The same for what is left: is_in(x, node) for is_in(x, list) in 'for node := list; ...' or is_in(x, l.first) in 'for node := l.first; ...', and f(s[i:]) for f(s) if the loop reads s[i]
for_what_is_left :: proc(node: ^Ast_Node, loop: Loop, changed: []Binding, state: ^State, only_variables := false) -> ^Ast_Node {
	Search :: struct {
		loop: Loop,
		changed: []Binding,
		state: ^State,
		only_variables, is_changed: bool,
	}
	search := Search{loop = loop, changed = changed, state = state, only_variables = only_variables}
	copied := rewritten(node, &search, proc(search: ^Search, node: ^Ast_Node) -> bool {
		replacement :: proc(search: ^Search, node: ^Ast_Node) -> ^Ast_Node {
			if node.type == .Field {
				be_quiet()
				scope := scope_of(search.state)
				place := evaluate_node(node, &scope) or_else {}
				if place.type == nil || place.kind != .Pointer && place.kind != .Union do return nil
				for binding in search.changed do if binding.value.type == place.type && binding.value.ast == place.ast do return make_node(.Ident, node.line, binding.name)
				return nil
			}
			whole := lookup(search.state.env[:], node.text) if node.type == .Ident else nil
			if whole == nil do return nil
			for binding in search.changed {
				if binding.name == node.text do return nil
				if binding.value.type == whole.value.type && binding.value.ast == whole.value.ast && !is_number(whole.value.ast) do return make_node(.Ident, node.line, binding.name)
			}
			if !search.only_variables && (whole.value.kind == .Slice || whole.value.kind == .String) do for binding in search.changed do if binding.value.kind == .Int && binding.value.ast == int_const(0) {
				for part in ([2]^ast.Node{search.loop.statement, search.loop.body}) do for read in find_all(part, ^ast.Index_Expr) {
					if plain_name(read.expr) == node.text && plain_name(read.index) == binding.name do return make_node(.Part, node.line, "[", copy_node(node), make_node(.Ident, node.line, binding.name), make_node(.None, node.line, ""))
				}
			}
			return nil
		}
		if node.type == .Ident || node.type == .Field do if other := replacement(search, node); other != nil && other.type == .Ident {
			node^, search.is_changed = other^, true
			return true
		}
		if is_call(node) {
			children := slice.clone_to_dynamic(node.children[:])
			for &child in children do if other := replacement(search, child); other != nil do child, search.is_changed = other, true
			node.children = children
		}
		return false
	})
	return copied if search.is_changed else nil
}

guess_both_ends :: proc(g: ^Guesses) {
	g.schema = .Both_Ends
	for part in from_both_ends(g.loop, g.changes, g.returned) do guess_node(g, part, text_of_new_node(part))
}

// for x < y do if ... do x += 1; else do y -= 1: what is outside is like one of the two ends, 'forall k in 0..<n :: (k < x || k > y) ==> a[k] <= a[x]
// || a[k] <= a[y]' for 'ensures forall k in 0..<n :: a[k] <= a[result]'.
from_both_ends :: proc(loop: Loop, changes: Changes, returned: Returned_After) -> []^Ast_Node {
	found: [dynamic]^Ast_Node
	condition := strip_parens(loop.condition).derived_expr.(^ast.Binary_Expr) or_else nil if loop.condition != nil else nil
	if condition == nil || condition.op.kind != .Lt && condition.op.kind != .Not_Eq do return nil
	ends := [2]string{plain_name(condition.left), plain_name(condition.right)}
	if !changes.names[ends[0]] || !changes.names[ends[1]] || !slice.contains(ends[:], name_of_returned(returned)) do return nil
	for clause in clauses_with(.Ensures) do for part in conjuncts_of_node(with_bodies_of_preds(clause.prop)) {
		if part.type != .Forall || len(part.children) != 2 || first(part).type_name.name != IN_RANGE || !mentions(part, name_of_result(verifier.theorem)) do continue
		line, ranges, says := part.line, last(part).children[0], last(last(part))
		at := proc(node: ^Ast_Node, name: string) -> ^Ast_Node { return replace_lets(node, {make_node(.Let, node.line, name_of_result(verifier.theorem), make_node(.Ident, node.line, name))}) }
		name := proc(line: int, name: string) -> ^Ast_Node { return make_node(.Ident, line, name) }
		k := first(part).text
		outside := join_nodes(.Or, join_nodes(.Less, name(line, k), name(line, ends[0])), join_nodes(.Less, name(line, ends[1]), name(line, k)))
		if mentions(ranges, name_of_result(verifier.theorem)) do continue
		append(&found, make_node(.Forall, line, "forall", copy_node(first(part)), join_nodes(.Implies, join_nodes(.And, ranges, outside), join_nodes(.Or, at(says, ends[0]), at(says, ends[1])))))
	}
	return found[:]
}

guess_same_answer :: proc(g: ^Guesses) {
	g.schema = .Same_Answer
	for clause in clauses_with(.Ensures) do for part in conjuncts_of_node(clause.prop) {
		if part.id != .Eq || first(part).text != name_of_result(verifier.theorem) || first(part).type != .Ident do continue
		answer := last(part)
		if left := for_what_is_left(answer, g.loop, g.changed[:], g.state); left != nil do guess_node(g, join_nodes(.Eq, left, answer), fmt.tprintf("%s is the same as %s", text_of_new_node(left), text_of_node(answer)))
		is_about_change := false
		for param in verifier.theorem.params do is_about_change ||= g.changes.names[param.name] && mentions(answer, param.name)
		if is_about_change && len(verifier.candidates) > 0 {
			guess_node(g, join_nodes(.Eq, answer, make_node(.Func, g.line, "old", answer)), fmt.tprintf("%s stays the same", text_of_node(answer)))
			verifier.candidates[len(verifier.candidates)-1].is_answer = true
		}
	}
}

guess_right_for_rest :: proc(g: ^Guesses) {
	g.schema = .Right_For_Rest
	if theorem := verifier.theorem; theorem.has_result && !has_named_results(theorem) {
		says: ^Ast_Node
		for clause in clauses_with(.Ensures) do for part in conjuncts_of_node(clause.prop) {
			if part.id != .Eq || first(part).type != .Ident || first(part).text != name_of_result(theorem) do says = join_nodes(.And, says, part) if says != nil else part
		}
		if says != nil {
			Search :: struct { theorem: ^Theorem, changes: Changes, is_changed: bool }
			search := Search{theorem = theorem, changes = g.changes}
			whole := rewritten(says, &search, proc(search: ^Search, node: ^Ast_Node) -> bool {
				if node.type == .Ident do for param in search.theorem.params do if param.name == node.text && search.changes.names[param.name] {
					node^ = make_node(.Func, node.line, "old", make_node(.Ident, node.line, node.text))^
					search.is_changed = true
					return true
				}
				return false
			})
			left := for_what_is_left(says, g.loop, g.changed[:], g.state, only_variables = true)
			clause := join_nodes(.Implies, left if left != nil else says, whole)
			if left != nil || search.is_changed do add_clause(g, {clause = clause, is_eventual = true}, "what is right for the rest is right for all of it")
		}
	}
}

guess_calls :: proc(g: ^Guesses) {
	g.schema = .Call_So_Far
	for walk in g.walks do for call in calls_for_the_part_that_is_done(walk, g.state) {
		for binding in g.changed do if binding.name != walk.index {
			if binding.value.kind == call.type.kind && !(call.type.kind == .Real && binding.value.type.length != call.type.length) do guess(g, fmt.tprintf("%s == %s", binding.name, call.text))
		}
	}
}

// What a loop calculates is often what a recursive pred says about the part that is done: how_many(a, i) for a how_many(a, len(a)), and sum(a[:i]) for
// a sum(a).
calls_for_the_part_that_is_done :: proc(walk: Walk, state: ^State) -> []Partial_Call {
	add_call :: proc(found: ^[dynamic]Partial_Call, node: ^Ast_Node, clause: ^Clause, changed: int, argument: string, type: ^Type) {
		MOST_CALLS :: 8
		arguments := make([]string, len(node.children))
		for &text, i in arguments do text = argument if i == changed else words_of_node(node.children[i], clause.source)
		if slice.contains(arguments, "") do return
		call := fmt.tprintf("%s(%s)", node.text, strings.join(arguments, ", "))
		for other in found do if other.text == call do return
		if len(found) < MOST_CALLS do append(found, Partial_Call{text = call, type = type})
	}
	be_quiet()
	found: [dynamic]Partial_Call
	for clause in clauses_of(verifier.theorem) do if clause.prop != nil && clause.type != .Decreases && clause.type != .Modifies {
		tree := with_bodies_of_preds(clause.prop)
		scope := scope_of(state)
		for node in nodes_in(tree) do if is_call(node) {
			args := make([]Value, len(node.children))
			if len(node.meanings) > 1 do for &arg, i in args do arg = evaluate_node(node.children[i], &scope) or_else {}
			pred, _, _ := meaning_for(node, args)
			if pred == nil || !pred.recursive || pred.is_opaque do continue
			type, is_known := named_type(pred.place, pred.result)
			if value, has_value := evaluate_node(node, &scope); !is_known && has_value do type, is_known = value.type, value.type != nil // its result is a T
			if !is_known do continue
			for part, i in node.children {
				if value, has_value := evaluate_node(part, &scope); (pred.types[i].is_slice || pred.types[i].is_elements) && has_value && value.kind == .Slice && part.type != .Part {
					steps := steps_from_end(length_of(value), walk, state) or_continue
					for step in steps..=max(steps, 1) {
						index := fmt.tprintf("%s + %d", walk.index, step) if step != 0 else walk.index
						add_call(&found, node, clause, i, fmt.tprintf("%s[:%s]" if walk.goes_up else "%s[%s:]", words_of_node(part, clause.source), index), type)
					}
					continue
				}
				if pred.types[i].name != "int" && pred.types[i].name != "Nat" && pred.types[i].name != "Zahl" || !is_just_a_name(pred.types[i]) do continue
				steps: i64
				if value, is_outside := evaluate_node(part, &scope); is_outside do steps = steps_from_end(value.ast, walk, state) or_continue
				for step in steps..=max(steps, 1) {
					index := fmt.tprintf("%s + %d", walk.index, step) if step != 0 else walk.index
					add_call(&found, node, clause, i, index, type)
				}
			}
		}
	}
	return found[:]
}

guess_taken_apart :: proc(g: ^Guesses) {
	g.schema = .Taken_Apart
	for binding in g.changed do if is_inductive(binding.value.type) {
		for way in ways_to_take_apart() do for x in g.numbers {
			before, rest, whole := fmt.tprintf("at(%s, #loop)", x), fmt.tprintf("%s(%s)", way.name, binding.name), fmt.tprintf("%s(at(%s, #loop))", way.name, binding.name)
			clause := fmt.tprintf("%s + %s == %s", change(x), rest, whole) if way.operation == "+" else fmt.tprintf("%s(%s, %s) == %s(%s, %s)", way.operation, x, rest, way.operation, before, whole)
			guess(g, clause, fmt.tprintf("%s and %s make %s", x, rest, whole))
		}
	}
}

// f(list) is max(list.value, f(list.next)), or with min or + instead of max
Way_To_Take_Apart :: struct {
	name, operation: string,
}

ways_to_take_apart :: proc() -> []Way_To_Take_Apart {
	found: [dynamic]Way_To_Take_Apart
	for theorem in verifier.procs do if theorem.runs[theorem] && theorem.declaration != nil && len(theorem.params) == 1 && may_rely_on(theorem) {
		calls_itself :: proc(node: ^ast.Expr, theorem: ^Theorem) -> bool {
			call, is_call := strip_parens(node).derived_expr.(^ast.Call_Expr)
			return is_call && plain_name(call.expr) == theorem.key
		}
		for node in nodes_in(theorem.lit.body) do #partial switch n in node.derived {
		case ^ast.Call_Expr:
			name := plain_name(n.expr)
			if (name == "max" || name == "min") && len(n.args) == 2 && (calls_itself(n.args[0], theorem) || calls_itself(n.args[1], theorem)) do append(&found, Way_To_Take_Apart{theorem.key, name})
		case ^ast.Binary_Expr:
			if n.op.kind == .Add && (calls_itself(n.left, theorem) || calls_itself(n.right, theorem)) do append(&found, Way_To_Take_Apart{theorem.key, "+"})
		}
	}
	for pred in verifier.preds do if pred.recursive && !pred.is_opaque && len(pred.params) == 1 && pred.body != nil do for node in nodes_in(pred.body) {
		if len(node.children) != 2 || node.id != .Plus && node.text != "max" && node.text != "min" do continue
		for child in node.children do if is_call(child) && child.text == pred.name {
			append(&found, Way_To_Take_Apart{pred.name, "+" if node.id == .Plus else node.text})
			break
		}
	}
	return found[:]
}

guess_rest_of_list :: proc(g: ^Guesses) {
	g.schema = .Rest_Of_List
	for binding in g.changed do for call in calls_for_the_rest(binding, g.state) {
		for x in g.numbers do if x != binding.name {
			if call.is_indexed do guess(g, fmt.tprintf("forall #k: Nat :: %s == %s", fmt.tprintf(call.text, "#k"), fmt.tprintf(call.whole, fmt.tprintf("%s + #k", change(x)))), fmt.tprintf("%s is what is left of the list after %s elements", binding.name, x))
			else do guess(g, fmt.tprintf("%s + %s == %s", change(x), call.text, call.whole), fmt.tprintf("%s and %s make %s", x, call.text, call.whole))
		}
	}
}

// With 'requires bst(root, low, high)' a walk down the tree is always in a tree, only with other limits: exists low, high: int :: bst(x, low, high)
guess_rest_of_set :: proc(g: ^Guesses) {
	g.schema = .Rest_Of_Set
	for set in known_sets(verifier.theorem) do for binding in g.changed do for i in 0..<len(set.children) {
		pred := set.meanings[0]
		if binding.value.kind != .Pointer || !is_into_heap(pred, i) || !changes_on_the_way(pred, i) do continue
		args := make([]string, len(set.children))
		limits: [dynamic]string
		for argument, j in set.children {
			args[j] = binding.name if j == i else text_of_node(argument)
			if j == i || !changes_on_the_way(pred, j) do continue
			args[j] = fmt.aprintf("%s_", pred.params[j])
			append(&limits, fmt.aprintf("%s: %s", args[j], text_of_type_name(pred.types[j])))
		}
		rest := fmt.tprintf("%s(%s)", set.text, strings.join(args, ", "))
		guess(g, rest if len(limits) == 0 else fmt.tprintf("exists %s :: %s", strings.join(limits[:], ", "), rest))
	}
}

Partial_Call :: struct {
	text, whole: string,
	type: ^Type,
	is_indexed: bool,
}

// length_of(list) and sum_from(a, 0) for a variable that is the list, or 0, before the loop: length_of(p), sum_from(a, i)
calls_for_the_rest :: proc(variable: Binding, state: ^State) -> []Partial_Call {
	be_quiet()
	found: [dynamic]Partial_Call
	for clause in clauses_with(.Ensures) {
		scope := scope_of(state)
		for node in nodes_in(clause.prop) do if is_recursive_call(node) {
			whole := words_of_node(node, clause.source)
			type, is_known := named_type(node.meanings[0].place, node.meanings[0].result)
			if whole == "" do continue
			is_bound := false
			for part in nodes_in(clause.prop) do is_bound ||= part.type == .Var && part.text == last(node).text
			if len(node.children) == 2 && is_bound && is_inductive(variable.value.type) && is_number_type(node.meanings[0].types[1].name) {
				if value, ok := evaluate_node(first(node), &scope); ok && value.ast == variable.value.ast do append(&found, Partial_Call{fmt.tprintf("%s(%s, %%s)", node.text, variable.name), fmt.tprintf("%s(at(%s, #loop), %%s)", node.text, variable.name), type, true})
			}
			if !is_known || type.kind != .Int do continue
			for part, i in node.children do if value := evaluate_node(part, &scope) or_continue; value.ast == variable.value.ast {
				arguments := make([]string, len(node.children))
				for &argument, j in arguments do argument = variable.name if i == j else words_of_node(node.children[j], clause.source)
				if !slice.contains(arguments, "") do append(&found, Partial_Call{text = fmt.tprintf("%s(%s)", node.text, strings.join(arguments, ", ")), whole = whole, type = type})
			}
		}
	}
	return found[:]
}

guess_in_progress :: proc(g: ^Guesses) {
	g.schema = .In_Progress
	for call in calls_in_progress(g.changed[:], g.state) do guess_node(g, call.clause, call.text)
}

// A pred can calculate as the loop does, with the result so far as another parameter: turned(b, nil) stays the same as turned(l, result) in
// for l := b; l != nil; l = l.next do result = new_clone(List{l.value, result}).
Call_In_Progress :: struct {
	clause: ^Ast_Node,
	text: string,
}

calls_in_progress :: proc(changed: []Binding, state: ^State) -> []Call_In_Progress {
	be_quiet()
	found: [dynamic]Call_In_Progress
	for clause in clauses_with(.Ensures) {
		scope := scope_of(state)
		for call in nodes_in(with_bodies_of_preds(clause.prop)) do if is_recursive_call(call) {
			now := copy_node(call)
			count := 0
			for &part in now.children {
				value := evaluate_node(part, &scope) or_break
				for binding in changed {
					is_same := binding.value.ast == value.ast if value.kind == binding.value.kind else value.kind == .Nil && is_inductive(binding.value.type) && is_true(is_nil(binding.value))
					if !is_same do continue
					part = make_node(.Ident, call.line, binding.name)
					count += 1
					break
				}
			}
			if count < 2 do continue
			parts := make([]string, len(now.children))
			for part, i in now.children do parts[i] = part.text if part != call.children[i] else text_of_node(part)
			append(&found, Call_In_Progress{join_nodes(.Eq, now, call), fmt.tprintf("%s(%s) == %s", call.text, strings.join(parts, ", "), text_of_node(call))})
		}
	}
	return found[:]
}

guess_same_difference :: proc(g: ^Guesses) {
	g.schema = .Same_Difference
	for walk in g.walks do if !walk.goes_up do for same in same_differences(walk, g.changes, g.state) do guess_node(g, same.clause, same.text)
}

// A loop that compares two numbers from the end stops at the first digit that is different: what is after i is the same for both, value(a,
// n) - value(a, i + 1) == value(b, n) - value(b, i + 1).
same_differences :: proc(walk: Walk, changes: Changes, state: ^State) -> []Call_In_Progress {
	be_quiet()
	index := lookup(state.env[:], walk.index)
	if index == nil || index.value.kind != .Int do return nil
	found: [dynamic]Call_In_Progress
	texts: map[string]bool
	scope := scope_of(state)
	for clause in clauses_with(.Ensures) do for node in nodes_in(clause.prop) {
		if len(node.children) != 2 || !is_recursive_call(first(node)) || !is_recursive_call(node.children[1]) do continue
		a, b := first(node), node.children[1]
		if a.meanings[0] != b.meanings[0] || len(a.children) != len(b.children) do continue
		positions: for argument, i in a.children {
			value := evaluate_node(argument, &scope) or_continue
			other := evaluate_node(b.children[i], &scope) or_continue
			if value.kind != .Int || other.kind != .Int do continue
			for name in changes.names do if mentions(argument, name) || mentions(b.children[i], name) do continue positions
			for step in i64(0)..=1 {
				start := add(index.value.ast, int_const(step))
				is_start :: proc(x, start: Term, state: ^State) -> bool { return slice.contains(equal_by_requires(simplified(x), state), simplified(start)) || simplified(x) == simplified(start) }
				if !is_start(value.ast, start, state) || !is_start(other.ast, start, state) do continue
				now := make_node(.Ident, node.line, walk.index)
				if step == 1 do now = join_nodes(.Plus, now, make_node(.Int, node.line, "1"))
				rest :: proc(call: ^Ast_Node, position: int, now: ^Ast_Node) -> ^Ast_Node {
					part := copy_node(call)
					part.children[position] = now
					return join_nodes(.Minus, call, part)
				}
				text := fmt.tprintf("what %s and %s have from %s on is the same", text_of_node(a), text_of_node(b), walk.index if step == 0 else fmt.tprintf("%s + 1", walk.index))
				if !texts[text] do append(&found, Call_In_Progress{join_nodes(.Eq, rest(a, i, now), rest(b, i, now)), text})
				texts[text] = true
			}
		}
	}
	return found[:]
}

guess_from_condition :: proc(g: ^Guesses) {
	g.schema = .Condition
	if g.loop.condition != nil && !g.loop.header.is_known do for either in parts_joined_by(.Cmp_Or, g.loop.condition) do for comparison in comparisons_in(either) {
		low, high := plain_name(comparison.low), plain_name(comparison.high)
		if slice.contains(g.numbers[:], low) && stays_the_same(comparison.high, g.changes) do guess(g, fmt.tprintf("%s <= %s", low, code_of(comparison.high)))
		if slice.contains(g.numbers[:], high) && stays_the_same(comparison.low, g.changes) do guess(g, fmt.tprintf("%s <= %s", code_of(comparison.low), high))
		if !comparison.is_included || !slice.contains(g.numbers[:], low) && !slice.contains(g.numbers[:], high) do continue
		guess(g, fmt.tprintf("Zahl(%s) <= Zahl(%s) + 1", code_of(comparison.low), code_of(comparison.high))) // i <= n ends with i == n + 1
	}
}

Comparison :: struct {
	low, high: ^ast.Expr,
	is_included: bool,
}

comparisons_in :: proc(condition: ^ast.Expr) -> []Comparison {
	found: [dynamic]Comparison
	for part in conjuncts_of(condition) {
		e := strip_parens(part).derived_expr.(^ast.Binary_Expr) or_continue
		#partial switch e.op.kind {
		case .Lt, .Lt_Eq: append(&found, Comparison{e.left, e.right, e.op.kind == .Lt_Eq})
		case .Gt, .Gt_Eq: append(&found, Comparison{e.right, e.left, e.op.kind == .Gt_Eq})
		}
	}
	return found[:]
}
