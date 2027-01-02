package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "z3"

/*
A loop is executed once, for any iteration: everything that it changes is forgotten, except for its invariants. Many of them can be
found without being written down:

	- After 'for i := a; i < b; i += 1' it is known that a <= i, and that i <= b or i == a. If the body doesn't change i then this
	  can't be wrong, so it isn't even proved. It also says that the loop ends.
	- Candidates, that could be true: the ensures and the requires for the part that is already done, a number that only ever gets
	  greater, or stays below another one.

Every candidate has a guard, a constant that says if it is used. The proof is first tried without them. If that fails then all are
assumed, and the ones that aren't true are taken away until all of the rest is kept. See use_candidates().
*/

Candidate :: struct {
	guard: Term,
	text: string,
	clause: ^Ast_Node,
	line, loop: int,
	schema: Schema,
	is_used, is_measure, is_guess, is_answer, has_product: bool,
	returns: string, // what the 'result' in text stands for: the variable that is returned, when it is one
}

Jump_Kind :: enum { Block, Switch, Loop } // a break without a label doesn't leave a block, and only a loop can continue

Jump_Target :: struct {
	kind: Jump_Kind,
	label: string,
	walks: []Walk,
	returned: Returned_After,
	depth: int,
	broken, continued, fallen: [dynamic]State,
}

label_of :: proc(statement: ^ast.Stmt) -> string {
	label := label_before(statement)
	return plain_name(label) if label != nil else ""
}

label_before :: proc(statement: ^ast.Stmt) -> (label: ^ast.Expr) {
	#partial switch s in statement.derived_stmt {
	case ^ast.For_Stmt:         label = s.label
	case ^ast.Range_Stmt:       label = s.label
	case ^ast.Switch_Stmt:      label = s.label
	case ^ast.Type_Switch_Stmt: label = s.label
	case ^ast.If_Stmt:          label = s.label
	case ^ast.Block_Stmt:       label = s.label
	}
	return
}

// Each one is a snapshot of what was there before its statement, like 'label' in a clause.
labels_in :: proc(body: ^ast.Stmt) -> []^ast.Ident {
	labels: [dynamic]^ast.Ident
	if body == nil do return nil
	find :: proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil do return nil
		if _, is_procedure := node.derived.(^ast.Proc_Lit); is_procedure do return nil
		label: ^ast.Expr
		#partial switch s in node.derived {
		case ^ast.For_Stmt, ^ast.Range_Stmt, ^ast.Switch_Stmt, ^ast.Type_Switch_Stmt, ^ast.If_Stmt, ^ast.Block_Stmt: label = label_before(cast(^ast.Stmt)node)
		}
		if label != nil do if ident, is_ident := label.derived_expr.(^ast.Ident); is_ident do append(cast(^[dynamic]^ast.Ident)visitor.data, ident)
		return visitor
	}
	visitor := ast.Visitor{visit = find, data = &labels}
	ast.walk(&visitor, body)
	return labels[:]
}

add_jump_target :: proc(depth: int, statement: ^ast.Stmt, kind := Jump_Kind.Loop) -> ^Jump_Target {
	append(&verifier.jump_targets, new_clone(Jump_Target{kind = kind, label = label_of(statement), depth = depth}))
	return verifier.jump_targets[len(verifier.jump_targets)-1]
}

add_candidate :: proc(text: string, line: int, is_measure := false) -> int {
	if len(verifier.candidates) == 0 do append(&verifier.candidates, Candidate{})
	append(&verifier.candidates, Candidate{guard = fresh_constant("guard", bool_sort), text = text, line = line, loop = verifier.loops, is_measure = is_measure})
	return len(verifier.candidates) - 1
}

add_candidate_check :: proc(state: ^State, candidate: int, condition: Term, kind: Goal_Kind, has_facts := false) {
	append(&verifier.checks, Check{path = with_witnesses(state.path, condition, state.env[:]), condition = condition, line = verifier.candidates[candidate].line, goal = {kind = kind, clause = verifier.candidates[candidate].text}, candidate = candidate, has_facts = has_facts})
}

Loop :: struct {
	statement, body: ^ast.Stmt,
	condition: ^ast.Expr,
	post: ^ast.Stmt,
	index, element, elements: string,
	key: string, // the second name, if it isn't the number of the element: for x, direction in table
	value: string, // for key, value in m
	over_map: string, // the name of m
	is_reversed: bool, // #reverse for ..., where count_through() found no name for the elements
	counted: string, // then #index still counts up from zero, and this is the other way round
	is_reference: bool, // for &x in ..., then x is another name for the element
	last: ^ast.Expr,
	is_over_runes: bool,
	is_over_set: bool, // it goes over all that could be in there, and leaves out what isn't
	header: Header,
}

Header :: struct {
	is_known: bool,
	name: string,
	bound: ^ast.Expr,
	goes_up, is_included: bool,
	shift: i64,
}

execute_loop :: proc(statement: ^ast.For_Stmt, states: [dynamic]State) -> (out: [dynamic]State, ok: bool) {
	before := states
	if statement.init != nil do before = execute_statement(statement.init, before) or_return
	header := read_header(statement)
	header.is_known &&= len(before) > 0 && comes_to_its_end(header, &before[0])
	return execute_iterations(Loop{statement = statement, body = statement.body, condition = statement.cond, post = statement.post, header = header}, before)
}

// for i := u8(0); i <= 255; i += 1 never ends: after 255 comes 0.
comes_to_its_end :: proc(header: Header, state: ^State) -> bool {
	i := lookup(state.env[:], header.name)
	if i == nil || i.value.type == nil || !is_integer_type(i.value.type) do return false
	if header.shift != 0 && i.value.kind != .Int do return false // i + 4 can be a small number again
	if !header.is_included do return true
	if is_unknown_number(i.value.type) do return false
	bound, is_constant := known_number(constant(header.bound).ast)
	limits := limits_of(i.value.type)
	return is_constant && i128(bound) != (limits.high if header.goes_up else limits.low)
}

// for i in a..<b | for i in a..=b | for x in array | for x, i in array | for &x in array | for x in Enum | for x in bit_set | for key, value in map
execute_range_loop :: proc(statement: ^ast.Range_Stmt, states: [dynamic]State) -> (out: [dynamic]State, ok: bool) {
	loop := Loop{statement = statement, body = statement.body}
	names: [2]string
	for value, i in statement.vals {
		if i >= 2 do return {}, unsupported(value.pos, "a third name in a loop")
		names[i] = plain_name(value)
		if reference, is_reference := value.derived_expr.(^ast.Unary_Expr); is_reference && reference.op.kind == .And {
			names[i], loop.is_reference = plain_name(reference.expr), true
		}
		if names[i] == "" do return {}, unsupported(value.pos, "anything but a name here")
		if names[i] == "_" do names[i] = ""
	}
	range, is_range := strip_parens(statement.expr).derived_expr.(^ast.Binary_Expr)
	is_range &&= range.op.kind == .Range_Half || range.op.kind == .Range_Full || range.op.kind == .Ellipsis
	if is_range {
		loop.index = names[0]
		if range.op.kind != .Range_Half do loop.last = range.right
	} else {
		loop.element, loop.index = names[0], names[1]
		loop.elements = plain_name(statement.expr)
	}
	for &state in states {
		low, high := int_value(int_const(0)), int_value(int_const(0))
		if is_range {
			// A range between two named members of a dense enum is a
			// subrange of the existing iteration over all its members.
			left, first := enum_default(range.left)
			right, last := enum_default(range.right)
			if left != nil && left == right && counts_from_zero(left) && lookup(state.env[:], left.name) == nil {
				members := members_of(left.name, &state) or_return
				loop.element, loop.index, loop.last = names[0], "#index", nil
				append(&state.env, Binding{name = "#elements", value = members})
				low = number_of_member(enum_value(left, first) or_return)
				high = number_of_member(enum_value(left, last) or_return)
			} else {
				low = evaluate(range.left, &state) or_return
				high = evaluate(range.right, &state) or_return
				if sized := low.type if low.kind == .Sized else high.type; sized.kind == .Sized && !is_bits(sized) { // for i in 0..<n, where n is an i32, and then i is one too
					low = as_type(low, sized, range.left) or_return
					high = to_zahl(as_type(high, sized, range.right) or_return)
					if range.op.kind != .Range_Half do has_to_hold(&state, less(high.ast, big_number(limits_of(sized).high)), statement.pos.line, fmt.tprintf("%s could be the largest %s, and a loop up to that one isn't supported", quoted(range.right), text_of_type(sized)))
				} else do for value, i in ([2]Value{low, high}) do if value.kind != .Int do return {}, unsupported((range.left if i == 0 else range.right).pos, "a loop over a range of '%s'", text_of_type(value.type))
			}
			if range.op.kind != .Range_Half do high.ast = add(high.ast, int_const(1))
		} else {
			members, is_enum := members_of(loop.elements, &state)
			if is_enum do loop.elements = ""
			elements := members if is_enum else evaluate_elements(statement.expr, &state) or_return
			if elements.kind == .Bit_Set {
				append(&state.env, Binding{name = "#members", value = elements})
				loop.is_over_set, loop.elements = true, ""
				if is_enum = true; elements.type.enumeration != nil {
					elements = members_of(elements.type.enumeration.name, &state) or_return
					if loop.element == "" do loop.element = "#element"
				} else {
					loop.element, loop.index = "", names[0]
					low.ast = int_const(i64(elements.type.lowest))
					elements.type = unique_type({kind = .Array, element = type_int, length = elements.type.length})
				}
			}
			if elements.kind == .String do loop.is_over_runes, loop.elements = true, ""
			if elements.kind == .Array && elements.type.enumeration != nil && names[1] != "" {
				if len(elements.type.enumeration.members) != elements.type.length do return {}, unsupported(statement.vals[1].pos, "a name for the keys, when some of them aren't in the enum,")
				loop.key, loop.index = names[1], ""
			}
			is_over_map := is_map(elements)
			if is_over_map {
				loop.element, loop.index, loop.value, loop.elements = names[0] if names[0] != "" else "#key", "", names[1], ""
				loop.over_map = name_of_map(statement.expr)
				elements = begin_with_map(loop, statement.expr, elements, &state) or_return
			}
			// Odin asks a dynamic array for its length in every round.
			is_same := false // is it the same slice in every round?
			if place, is_variable := place_of(statement.expr, &state); is_variable && elements.kind == .Slice && value_of_target(state.env[place.variable].value, place.path).kind != .Array {
				changes: Changes
				find_changes(&changes, loop.body)
				add_what_is_behind(&changes, state.env[:])
				name := state.env[place.variable].name
				is_resized := changes.lengths[name] || is_reassigned(loop.body, name)
				if len(place.path) > 0 {
					is_same = !may_resize_part(changes, state.env[place.variable], place.path)
					is_resized ||= elements.is_dynamic && !is_same
				}
				if is_resized do return {}, unsupported(statement.pos, "a loop over %s that changes how long it is,", quoted(statement.expr))
			}
			length := length_of(elements)
			if length == nil do return {}, unsupported(statement.expr.pos, "a loop over this")
			high.ast = add(low.ast, length) if loop.is_over_set else length
			switch {
			case is_over_map: append(&state.env, Binding{name = "#elements", value = elements})
			case loop.is_reference || is_same && loop.elements == "" && !loop.is_over_runes && elements.memory != nil:
				place, is_variable := place_of(statement.expr, &state)
				if !is_variable do return {}, unsupported(statement.expr.pos, "changing the elements of something without a name")
				if place.low == nil do place.low = int_const(0)
				append(&state.env, Binding{name = "#elements", value = named_place(place, &state, length)})
				loop.elements = "#elements"
			case is_pointer_to_array(name_value(state.env[:], plain_name(statement.expr)) or_else {}): // what is behind it can still change
				place, is_variable := place_of(statement.expr, &state)
				place.is_name, place.low = true, nil
				append(&state.env, Binding{name = "#elements", value = named_place(place, &state) if is_variable else elements})
				loop.elements = "#elements"
			case loop.elements == "" && !loop.is_over_runes:
				// Arrays are values. Keep the evaluated array, including a call
				// result, for the entire loop. A write to the memory of a slice that is in a struct changes it here too, see note_write().
				is_kept := elements.kind == .Array || elements.kind == .Slice && (elements.is_loose || elements.memory != nil || is_new_slice(statement.expr)) || is_enum || is_transmuted(statement.expr)
				if !is_kept do return {}, unsupported(statement.expr.pos, "a loop over something without a name")
				append(&state.env, Binding{name = "#elements", value = elements})
			}
		}
		if looked_at := lookup(state.env[:], "#map").value.record.fields[BELONGS].type.element if loop.value != "" else elements_looked_at(loop, state.env[:]); looked_at != nil && !loop.is_reference && has_map(looked_at) {
			changes: Changes
			find_changes(&changes, loop.body)
			if changes_a_map(changes, state.env[:]) do return {}, unsupported(statement.pos, "a loop over something with maps in it that changes a map (each element is a copy, and sees that too)")
		}
		if statement.reverse {
			if is_range || loop.is_over_set || loop.is_over_runes || loop.value != "" || loop.element == "#key" || loop.is_reference || loop.key != "" do return {}, unsupported(statement.pos, "'#reverse' for this")
			loop.is_reversed, loop.counted, loop.index = true, loop.index, ""
		}
		if loop.index == "" do loop.index = "#index"
		append(&state.env, Binding{name = "#end", value = high}, Binding{name = loop.index, value = low})
	}
	return execute_iterations(loop, states)
}

// What 'x' is in this loop, or nil if it has no x
elements_looked_at :: proc(loop: Loop, env: []Binding) -> ^Type {
	elements := lookup(env, loop.elements if loop.elements != "" else "#elements")
	return elements.value.type.element if loop.element != "" && elements != nil && elements.value.type != nil else nil
}

/*
A loop over a map goes over its keys in some order that nobody knows. So they are a slice with each of them exactly once, and 'places' says for
each one where it is in there.
*/
begin_with_map :: proc(loop: Loop, expression: ^ast.Expr, given: Value, state: ^State) -> (keys: Value, ok: bool) {
	whole := given
	if whole.kind == .Pointer {
		has_to_hold(state, not(is_nil(whole)), expression.pos.line, "the pointer to a map is nil in a loop over it")
		whole = behind(whole)
	}
	place, is_variable := place_of(expression, state)
	if is_variable {
		// v = x with 'for k, &v in m' changes what belongs to a key, and that is all right.
		value := ""
		if loop.is_reference && len(names_declared_in(loop.body, loop.value)) == 0 do value = loop.value
		changes: Changes
		find_changes(&changes, loop.body, follows = false)
		follow_other_names(&changes, value)
		add_what_is_behind(&changes, state.env[:])
		if name := state.env[place.variable].name; changes.names[name] do return {}, unsupported(loop.statement.pos, "a loop over '%s' that puts something into it or takes something out,", name)
		place.is_name, place.low = true, nil
		append(&state.env, Binding{name = "#map", value = named_place(place, state)})
	} else {
		if loop.is_reference do return {}, unsupported(expression.pos, "changing the elements of something without a name")
		append(&state.env, Binding{name = "#map", value = whole})
	}
	is_there := get_field(whole, IS_THERE)
	type := key_of(is_there.type)
	keys = {type = unique_type({kind = .Slice, element = type}), ast = fresh_constant("keys", z3.mk_array_sort(z3_context, int_sort, sort_of(type))), len = number_of_keys(whole), is_loose = true}
	places := fresh_constant("places", z3.mk_array_sort(z3_context, sort_of(type), int_sort))
	i, k := fresh_constant("i", int_sort), fresh_constant("k", sort_of(type))
	key, is_key, at := element_at(keys.ast, i), element_at(is_there.ast, k), element_at(places, k)
	assume(state, for_all({i}, {pattern(key)}, implies(and(at_most(int_const(0), i), less(i, keys.len)), and(and(element_at(is_there.ast, key), equal(element_at(places, key), i)), equal(as_int({type = type, ast = key}).ast, key)))))
	assume(state, for_all({k}, {pattern(is_key)} if allowed_in_pattern(is_key) else {pattern(at)}, implies(is_key, and(and(at_most(int_const(0), at), less(at, keys.len)), equal(element_at(keys.ast, at), k)))))
	if loop.over_map != "" do note_seen(state, loop.over_map, is_there, keys, places)
	return keys, true
}

name_of_map :: proc(expression: ^ast.Expr) -> string {
	behind, is_behind := strip_parens(expression).derived_expr.(^ast.Deref_Expr)
	return plain_name(behind.expr if is_behind else expression)
}

names_declared_in :: proc(node: ^ast.Node, name: string) -> []^ast.Expr {
	found: [dynamic]^ast.Expr
	for part in nodes_in(node) do #partial switch n in part.derived {
	case ^ast.Value_Decl: for declared in n.names do if plain_name(declared) == name do append(&found, declared)
	case ^ast.Range_Stmt: for declared in n.vals do if plain_name(declared) == name do append(&found, declared)
	}
	return found[:]
}

members_of :: proc(name: string, state: ^State) -> (elements: Value, ok: bool) {
	if name == "" || lookup(state.env[:], name) != nil do return
	enumeration := read_enum(name)
	if enumeration == nil || !counts_from_zero(enumeration) do return
	for member, i in enumeration.members {
		value := enum_value(enumeration, member) or_return
		if i == 0 {
			elements.type = unique_type({kind = .Array, element = value.type, length = len(enumeration.members)})
			elements.ast = z3.mk_const_array(z3_context, int_sort, value.ast)
		} else do elements.ast = with_element(elements.ast, int_const(i64(i)), value.ast)
	}
	return elements, elements.type != nil
}

execute_iterations :: proc(loop: Loop, before: [dynamic]State) -> (out: [dynamic]State, ok: bool) {
	theorem := verifier.theorem
	line := loop.statement.pos.line
	spec := theorem.loops[loop.statement.pos.offset]
	if !loop.is_over_runes && len(spec.clauses) == 0 && !spec.broken do if rounds, is_known := rounds_of(loop, before[:]); is_known {
		return execute_rounds(loop, before, rounds)
	}
	if verifier.defining != nil do return
	if verifier.inlining > 0 do return {}, unsupported(loop.statement.pos, "a loop in a procedure without clauses")
	if spec.broken do return {}, not_verified(line, "a clause of this loop can't be read, see above")
	decreases: ^Ast_Node
	invariants: [dynamic]Clause
	for clause in spec.clauses do if !clause.is_off {
		if clause.type == .Decreases && decreases == nil do decreases = clause.prop
		else if clause.type == .Invariant do append(&invariants, clause)
		else do return {}, not_verified(line, "a loop can only have invariants and one decreases")
	}
	is_range := loop.condition == nil && loop.post == nil && loop.header == {} && is_range_loop(loop.statement)
	changes := Changes{}
	if loop.condition != nil do find_changes(&changes, loop.condition)
	if loop.post != nil do find_changes(&changes, loop.post)
	find_changes(&changes, loop.body)
	if len(before) == 0 do return before, true
	for state in before do add_what_is_behind(&changes, state.env[:])
	// A switch just before a loop otherwise duplicates every iteration
	// and every subsequent loop for each incoming branch.
	before := before
	if len(before) >= 3 && len(invariants) > 0 do before = with_fewer_states(before, 1)
	candidates := candidates_for(loop, changes, &before[0], is_range)
	ending: ^Ending
	if decreases == nil && !is_range && !loop.header.is_known {
		ending = ending_of_loop(loop, changes, &before[0], invariants[:])
		append(&verifier.endings, ending)
	}
	depth := len(before[0].env)
	target := add_jump_target(depth, loop.statement)
	target.walks, target.returned = walks_of(loop, changes, &before[0], is_range), returned_after(loop.statement)
	defer pop(&verifier.jump_targets)
	for state in before {
		state := state
		entry := slice.clone(state.env[:])
		check_invariants(invariants[:], &state, line, .Before_Loop) or_return
		for &candidate in candidates do candidate.memory.before = state.memory
		check_candidates(candidates, &state, entry, .Before_Loop)
		memory := state.memory
		others_make_memory(&state)
		for binding, i in entry[:depth] do if value := binding.value; value.type != nil && value.ast != nil {
			if value.kind == .Slice && changes.lengths[binding.name] do forget_places_in(&state, i)
			if value.kind != .Record || !changes.names[binding.name] || is_map(value) || !has_inner_slices(value.type) do continue
			for _, j in value.record.fields do if changes.is_whole[binding.name] || written_in(changes, value.record, j, binding.name) & {.Length, .All} != {} do forget_places_in(&state, i, {{field = j}})
		}
		for &binding, i in state.env[:depth - (2 if is_range else 0)] do if changes.names[binding.name] || changes.behind[i] || changes.through[binding.name] && binding.value.kind == .Slice {
			if place, is_other := binding.value.special.(^Place); is_other {
				if !place.is_name && place.low != nil && place.variable >= 0 && is_reassigned(loop.statement, binding.name) {
					// s = s[1:] is another part of the same slice in each round.
					moved := new_clone(place^)
					moved.low, binding.value.len = fresh_constant("low", int_sort), fresh_length(binding.name)
					binding.value.special = moved
					whole := as_slice(value_of_target(state.env[place.variable].value, place.path))
					assume(&state, and(is_length(binding.value.len), and(at_most(int_const(0), moved.low), at_most(add(moved.low, binding.value.len), whole.len))))
				}
				continue // the variable that it is for changes, see below
			}
			if lookup_position(entry[:depth], binding.name) != i && binding.value.kind != .Slice && !changes.behind[i] do continue
			length := binding.value.len if !changes.lengths[binding.name] else nil
			before := binding.value
			if heap_pointer(before.type) && !changes.is_whole[binding.name] || only_deep(changes, binding.name, before) do continue // see loop_changes()
			if places, are_known := places_written_in(loop, changes, binding.name, &state); are_known && before.kind == .Slice {
				for place in places do binding.value.ast = with_element(binding.value.ast, place, stored(before.type.element, fresh(&state, binding.name, before.type.element)))
				continue
			}
			if is_map(before) && loop.value != "" && loop.is_reference && loop_map_position(state) == i { // the keys stay
				values := get_field(before, BELONGS)
				binding.value = with_change(before, {{field = BELONGS}}, fresh(&state, binding.name, values.type))
				continue
			}
			if rest, is_known := outside_of_regions(&state, binding, i, changes.lengths[binding.name]); is_known do binding.value = rest
			else do binding.value = fresh(&state, binding.name, binding.ghost_type) if binding.ghost_type != nil else fresh_real(&state, binding.name, before.type, length)
			if before.kind == .Slice && !changes.lengths[binding.name] do binding.value.memory = before.memory
			if before.kind != .Record || changes.is_whole[binding.name] do continue
			binding.value = with_old_fields(&state, binding.value, before, changes, binding.name, memory)
		}
		loop_changes(&state, entry[:depth], loop, changes)
		for _, i in state.env do tell_the_others(&state, i)
		start := slice.clone(state.env[:depth])
		state.abstract = true
		index, end: Term
		if is_range {
			end = state.env[depth-2].value.ast
			index = fresh_constant("index", int_sort)
			low := entry[depth-1].value.ast
			from := interval_of(entry[depth-1].value)
			is_in_order := from.high <= interval_of(state.env[depth-2].value).low
			assume(&state, and(at_most(low, index), at_most(index, end) if is_in_order else or(at_most(index, end), equal(index, low))))
			counting := int_value(index)
			if its := entry[depth-1].value.type; its.kind == .Sized do counting.type = its
			state.env[depth-1].value = with_interval(counting, {from.low, max(from.high, interval_of(state.env[depth-2].value).high)})
		}
		if loop.header.is_known do assume_header(loop.header, &state, entry)
		if verifier.collected.is_collecting do collect_ideas(loop, changes, &state, entry, invariants[:])
		scope := scope_of(&state)
		for clause in invariants do assume(&state, evaluate_clause(clause, &scope) or_return)
		assume_candidates(candidates, &state, entry)
		note_use(.Invariant, invariants[:], scope_of(&state), line)
		state.round = begin_round(loop.statement, state.env[:depth], entry)
		if is_range do append(&verifier.indices, index)
		else if loop.header.is_known do append(&verifier.indices, lookup(state.env[:], loop.header.name).value.ast)
		if loop.condition != nil {
			condition := evaluate_kind(loop.condition, &state, .Bool) or_return
			append(&out, fork(&state, not(condition.ast)))
			assume(&state, condition.ast)
		} else if is_range {
			append(&out, fork(&state, at_most(end, index)))
			assume(&state, less(index, end))
			add_element(loop, &state)
			if loop.over_map != "" do note_next_key(loop.over_map, &state)
		}
		measure: []Term
		if decreases != nil {
			scope = scope_of(&state)
			measure = evaluate_measure(decreases, &scope) or_return
		}
		if ending != nil do start_ending(ending, state.env[:])
		after: [dynamic]State
		append(&after, state)
		clear(&target.continued)
		leave_out_others(loop, after, target) or_return
		after = execute_statement(loop.body, after) or_return
		append(&after, ..target.continued[:])
		after = leave_scope(after, depth) or_return
		if loop.post != nil && len(after) > 0 do after = execute_statement(loop.post, after) or_return
		for &end_state in after {
			must_stand_for_the_same(loop, start, end_state.env[:depth]) or_return
			for binding, i in end_state.env[:depth] do if start[i].value.ast == entry[i].value.ast && start[i].value.ast != binding.value.ast && !is_gone(binding.value) && binding.value.type != nil && has_inside(binding.value.type, {.Slice}) {
				return {}, unsupported(loop.statement.pos, "a loop that writes to memory of '%s' by another name", binding.name)
			}
			for binding, i in end_state.env[:depth] do if binding.value.ast != start[i].value.ast && !is_gone(binding.value) do must_be_there(&end_state, binding.value, line, fmt.tprintf("after a round '%s'", binding.name))
			if is_range {
				step := int_const(1)
				if loop.is_over_runes {
					// The second variable is a byte offset. Even an invalid UTF-8 sequence consumes a byte.
					step = fresh_constant("width", int_sort)
					assume(&end_state, and(is_between(step, {1, 4}), at_most(add(index, step), end)))
				}
				end_state.env[depth-1].value.ast = add(index, step)
			}
			check_invariants(invariants[:], &end_state, line, .After_Round) or_return
			check_candidates(candidates, &end_state, entry, .After_Round)
			if ending != nil do check_endings(&end_state, ending, end_state.env[:])
			if decreases == nil do continue
			scope = scope_of(&end_state)
			must_be_smaller(&end_state, evaluate_measure(decreases, &scope) or_return, measure, line, "an iteration")
		}
	}
	append(&out, ..target.broken[:])
	return out, true
}

// What is proved about a round is only true for the next one if no name stands for something else by then.
must_stand_for_the_same :: proc(loop: Loop, start, end: []Binding) -> (ok: bool) {
	for binding, i in start do if !is_gone(binding.value) && !is_same_place(binding.value, end[i].value) {
		a, a_is_one := binding.value.special.(^Place)
		b, b_is_one := end[i].value.special.(^Place)
		if a_is_one && b_is_one && a.low != nil && b.low != nil {
			moved := b^
			moved.low = a.low
			if is_reassigned(loop.statement, binding.name) && is_same_place({special = a}, {special = &moved}) do continue
		}
		what := "may have been deleted" if is_gone(end[i].value) else "stands for a part of another variable"
		return unsupported(loop.statement.pos, "a loop where '%s' %s after a round, and didn't before it", binding.name, what)
	}
	return true
}

// The names from inside of the loop, which are something else in every round
names_inside :: proc(loop: Loop) -> (own: map[string]bool, ok: bool) {
	own[loop.index], own[loop.element] = true, true
	for node in nodes_in(loop.statement) do #partial switch n in node.derived {
	case ^ast.Value_Decl: for declared in n.names do own[plain_name(declared)] = true
	case ^ast.Range_Stmt: for declared in n.vals do own[plain_name(declared)] = true
	case ^ast.Type_Switch_Stmt, ^ast.Proc_Lit: return
	}
	return own, true
}

// If a loop only writes to a[i], and i stays the same, then all other elements do too.
places_written_in :: proc(loop: Loop, changes: Changes, name: string, state: ^State) -> (places: []Term, are_known: bool) {
	MOST :: 4
	if !changes.elements[name] || changes.lengths[name] || changes.by_another_name[name] || changes.through[name] do return
	be_quiet()
	own := names_inside(loop) or_return
	found: [dynamic]Term
	for part in ([]^ast.Node{loop.condition, loop.post, loop.body}) do if part != nil do for node in nodes_in(part) do #partial switch n in node.derived {
	case ^ast.Assign_Stmt: for lhs in n.lhs {
		target, index := strip_parens(lhs), (^ast.Index_Expr)(nil)
		for {
			#partial switch e in target.derived_expr {
			case ^ast.Index_Expr:    target, index = strip_parens(e.expr), e; continue
			case ^ast.Selector_Expr: target, index = strip_parens(e.expr), nil; continue
			case ^ast.Deref_Expr:    target, index = strip_parens(e.expr), nil; continue
			}
			break
		}
		if plain_name(target) != name do continue
		if index == nil || !stays_the_same(index.index, changes) do return
		for ident in find_all(index.index, ^ast.Ident) do if own[ident.name] do return
		value, ok := evaluate(index.index, state)
		if !ok || value.kind != .Int do return
		add_once(&found, value.ast)
	}
	case ^ast.Call_Expr:  for arg in n.args do if plain_name(n.expr) != "len" && name_behind(arg) == name do return
	case ^ast.Unary_Expr: if n.op.kind == .And && len(find_all(n.expr, ^ast.Ident)) > 0 && find_all(n.expr, ^ast.Ident)[0].name == name do return
	case ^ast.Range_Stmt: if name_behind(n.expr) == name do return
	}
	return found[:], len(found) > 0 && len(found) <= MOST
}

leave_out_others :: proc(loop: Loop, states: [dynamic]State, target: ^Jump_Target) -> (ok: bool) {
	for &state in states do if loop.is_over_set {
		is_member := is_member_of(lookup(state.env[:], loop.element if loop.element != "" else loop.index).value, lookup(state.env[:], "#members").value) or_return
		append(&target.continued, fork(&state, not(is_member.ast)))
		assume(&state, is_member.ast)
	}
	return true
}

add_element :: proc(loop: Loop, state: ^State) {
	key: Value
	if loop.key != "" {
		type := lookup(state.env[:], loop.elements if loop.elements != "" else "#elements").value.type
		key, _ = member_with_number(type.enumeration, add(state.env[len(state.env)-1].value.ast, int_const(i64(type.lowest))))
	}
	defer if loop.key != "" || loop.counted != "" do append(&state.env, Binding{name = loop.key if loop.key != "" else loop.counted, value = key})
	if loop.element == "" do return
	if loop.is_over_runes {
		// Over-approximate decoding. No equality with the byte at this position is implied.
		c := fresh(state, loop.element, basic_type("rune"))
		assume(state, is_between(to_zahl(c).ast, {0, 0x10ffff}))
		append(&state.env, Binding{name = loop.element, value = c})
		return
	}
	index := state.env[len(state.env)-1].value.ast
	elements := lookup(state.env[:], loop.elements if loop.elements != "" else "#elements").value
	if loop.is_reversed {
		index = simplified(sub(sub(state.env[len(state.env)-2].value.ast, int_const(1)), index))
		if loop.counted != "" do key = int_value(index)
	}
	if loop.is_reference && loop.value == "" {
		place := elements.special.(^Place)^
		place = inside_of(place, {index = simplified(add(place.low, index))})
		place.is_name = true
		append(&state.env, Binding{name = loop.element, value = named_place(place, state)})
		return
	}
	element := element_of(elements, index)
	append(&state.env, Binding{name = loop.element, value = element, is_copy = has_map(element.type)})
	if loop.value == "" do return
	whole, number := lookup(state.env[:], "#map").value, stored(element.type, as_int(element))
	assume(state, is_key(whole, number))
	value := element_of_map(whole, number)
	if loop.is_reference {
		place := inside_of(whole.special.(^Place)^, {index = number, is_key = true})
		place.is_name = true
		value = named_place(place, state)
	}
	append(&state.env, Binding{name = loop.value, value = value, is_copy = !loop.is_reference && has_map(value.type)})
}

MOST_ROUNDS :: 16

rounds_of :: proc(loop: Loop, states: []State) -> (rounds: i64, is_known: bool) {
	is_range := is_range_loop(loop.statement)
	if len(states) == 0 || !is_range && (!loop.header.is_known || len(conjuncts_of(loop.condition)) != 1) do return
	for state, i in states {
		start, end := state.env[len(state.env)-1].value, Value{}
		if is_range do end = state.env[len(state.env)-2].value
		else {
			state := state
			start = lookup(state.env[:], loop.header.name).value
			end = evaluate(loop.header.bound, &state) or_return
			if !has_numbers(start.type) || !has_numbers(end.type) do return
		}
		n := known_number(simplified(sub(end.ast, start.ast))) or_return
		if !is_range do n = (n if loop.header.goes_up else -n) + i64(loop.header.is_included) - loop.header.shift
		n = max(n, 0)
		if i > 0 && n != rounds || n > MOST_ROUNDS do return
		rounds = n
	}
	return rounds, true
}

begin_round :: proc(loop: ^ast.Stmt, env, entry: []Binding) -> ^Round {
	changed: [dynamic]Binding
	for binding, i in env do if binding.value.ast != entry[i].value.ast && binding.name[0] != '#' do append(&changed, binding)
	return new_clone(Round{loop.pos.line, loop.pos.offset, verifier.loops, changed[:]})
}

// One round after the other, without invariants. With a spec what comes after the last round is left out.
execute_rounds :: proc(loop: Loop, before: [dynamic]State, rounds: i64) -> (out: [dynamic]State, ok: bool) {
	out = before
	if len(before) == 0 do return out, true
	depth := len(before[0].env)
	target := add_jump_target(depth, loop.statement)
	defer pop(&verifier.jump_targets)
	for _ in 0..<rounds {
		if len(out) == 0 do break // all of them have left
		for &state in out do add_element(loop, &state)
		clear(&target.continued)
		leave_out_others(loop, out, target) or_return
		out = execute_statement(loop.body, out) or_return
		append(&out, ..target.continued[:])
		out = leave_scope(out, depth) or_return
		if loop.post != nil && len(out) > 0 do out = execute_statement(loop.post, out) or_return
		if loop.header.is_known do for &state in out {
			index := &lookup(state.env[:], loop.header.name).value
			if n, is_number := known_number(simplified(index.ast)); is_number do index.ast = int_const(n)
		}
		if is_range_loop(loop.statement) do for &state in out do state.env[depth-1].value.ast = simplified(add(state.env[depth-1].value.ast, int_const(1)))
		out = with_fewer_states(out)
	}
	append(&out, ..target.broken[:])
	return with_fewer_states(out), true
}

MOST_STATES :: 4
MOST_WAYS :: 8

// Every 'if' can double the ways to get here, so its two ways become one again, and all of them if there still are too many.
with_fewer_states :: proc(states: [dynamic]State, threshold := MOST_STATES) -> [dynamic]State {
	last_condition :: proc(path: Term) -> (before, condition: Term) {
		if is_operation(path, z3.OP_AND) && argument_count(path) == 2 do return argument(path, 0), argument(path, 1)
		return true_formula, path
	}
	states := states
	again: for {
		for &state, i in states do for other, j in states[i+1:] {
			before, condition := last_condition(state.path)
			other_before, other_condition := last_condition(other.path)
			if before != other_before || other_condition != not(condition) do continue
			if !join_states(&state, other, condition) do continue
			state.path = before
			ordered_remove(&states, i + 1 + j)
			continue again
		}
		break
	}
	if len(states) <= threshold do return states
	all: [dynamic]State
	later: [dynamic]Term
	#reverse for state, i in states {
		one := state
		if len(all) > 0 {
			if !join_states(&one, all[0], what_separates(state.path, later[:])) do return states
			one.path = either(state.path, all[0].path)
			all[0] = one
		} else do append(&all, one)
		append(&later, state.path)
	}
	return all
}

join_states :: proc(state: ^State, other: State, condition: Term) -> bool {
	if state.round != other.round || len(state.env) != len(other.env) || len(state.labels) != len(other.labels) do return false
	for label, i in state.labels {
		if label.name != other.labels[i].name || len(label.env) != len(other.labels[i].env) do return false
		for binding, j in label.env {
			b := other.labels[i].env[j]
			if binding.name != b.name || binding.value.type != b.value.type || binding.value.ast != b.value.ast || binding.value.len != b.value.len do return false
		}
	}
	for binding, i in state.env {
		a, b := binding.value, other.env[i].value
		if binding.name != other.env[i].name || binding.later != other.env[i].later || binding.ghost_type != other.env[i].ghost_type || a.type != b.type || a.is_loose != b.is_loose || a.is_untyped != b.is_untyped || !is_same_place(a, b) || (a.len == nil) != (b.len == nil) do return false
	}
	env := slice.clone_to_dynamic(state.env[:])
	for &binding, i in env {
		value, second := &binding.value, other.env[i].value
		value.unbounded ||= second.unbounded
		if value.ast == nil do continue
		interval := union_of(interval_of(value^), interval_of(second)) if has_numbers(value.type) else {}
		value.ast = if_then_else(condition, value.ast, second.ast)
		if has_numbers(value.type) do with_interval(value^, interval)
		if value.len != nil do value.len = if_then_else(condition, value.len, second.len)
		if value.memory != second.memory do value.memory = if_then_else(condition, value.memory, second.memory) if value.memory != nil && second.memory != nil else nil
	}
	state.env = env
	if a, b := state.memory, other.memory; a != b do state.memory = simplified(if_then_else(less(a, b), b, a)) if a != nil && b != nil else nil
	state.abstract ||= other.abstract
	return true
}

is_range_loop :: proc(statement: ^ast.Stmt) -> bool { _, is_range := statement.derived_stmt.(^ast.Range_Stmt); return is_range }

check_invariants :: proc(invariants: []Clause, state: ^State, line: int, kind: Goal_Kind) -> (ok: bool) {
	scope := scope_of(state)
	for clause in invariants {
		condition := evaluate_clause(clause, &scope, is_claimed = true) or_return
		must_be_true(state, condition, line, {kind = kind, clause = clause.text}, verifier.clause_has_facts)
	}
	return true
}

read_header :: proc(statement: ^ast.For_Stmt) -> (header: Header) {
	if statement.cond == nil || statement.post == nil do return
	step, is_assignment := statement.post.derived_stmt.(^ast.Assign_Stmt)
	if !is_assignment || len(step.lhs) != 1 || len(step.rhs) != 1 || step.op.kind != .Add_Eq && step.op.kind != .Sub_Eq do return
	if one, is_literal := strip_parens(step.rhs[0]).derived_expr.(^ast.Basic_Lit); !is_literal || one.tok.text != "1" do return
	name := plain_name(step.lhs[0])
	goes_up := step.op.kind == .Add_Eq
	in_body, everywhere: Changes
	find_changes(&in_body, statement.body)
	find_changes(&in_body, statement.cond)
	find_changes(&everywhere, statement.body)
	find_changes(&everywhere, statement.post)
	if name == "" || in_body.names[name] do return
	for part in conjuncts_of(statement.cond) {
		comparison := strip_parens(part).derived_expr.(^ast.Binary_Expr) or_continue
		left, right, op := comparison.left, comparison.right, comparison.op.kind
		if plain_name(right) == name {
			left, right = right, left
			#partial switch op {
			case .Lt: op = .Gt
			case .Gt: op = .Lt
			case .Lt_Eq: op = .Gt_Eq
			case .Gt_Eq: op = .Lt_Eq
			}
		}
		shift: i64
		if sum, is_sum := strip_parens(left).derived_expr.(^ast.Binary_Expr); is_sum && sum.op.kind == .Add && goes_up && plain_name(sum.left) == name {
			shift = known_number(constant(sum.right).ast) or_continue
			if shift < 0 || shift > MOST_STEPS do continue
			left = sum.left
		}
		if plain_name(left) != name || !stays_the_same(right, everywhere) do continue
		if goes_up && op != .Lt && op != .Lt_Eq || !goes_up && op != .Gt && op != .Gt_Eq do continue
		is_included := op == .Lt_Eq || op == .Gt_Eq
		if is_included do _ = known_number(constant(right).ast) or_continue
		return {is_known = true, name = name, bound = right, goes_up = goes_up, is_included = is_included, shift = shift}
	}
	return
}

conjuncts_of :: proc(expression: ^ast.Expr) -> []^ast.Expr { return parts_joined_by(.Cmp_And, expression) }

parts_joined_by :: proc(op: tokenizer.Token_Kind, expression: ^ast.Expr) -> []^ast.Expr {
	parts: [dynamic]^ast.Expr
	add :: proc(parts: ^[dynamic]^ast.Expr, op: tokenizer.Token_Kind, expression: ^ast.Expr) {
		if binary, is_binary := strip_parens(expression).derived_expr.(^ast.Binary_Expr); is_binary && binary.op.kind == op {
			add(parts, op, binary.left)
			add(parts, op, binary.right)
		} else do append(parts, expression)
	}
	add(&parts, op, expression)
	return parts[:]
}

stays_the_same :: proc(expression: ^ast.Expr, changes: Changes) -> bool {
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Ident: return !changes.names[e.name]
	case ^ast.Basic_Lit: return e.tok.kind == .Integer
	case ^ast.Call_Expr: return built_in_called(e) == "len" && len(e.args) == 1 && plain_name(e.args[0]) != "" && !changes.lengths[plain_name(e.args[0])]
	case ^ast.Binary_Expr: return (e.op.kind == .Add || e.op.kind == .Sub) && stays_the_same(e.left, changes) && stays_the_same(e.right, changes)
	}
	return false
}

assume_header :: proc(header: Header, state: ^State, entry: []Binding) {
	be_quiet()
	bound, ok := evaluate(header.bound, state)
	i := lookup(state.env[:], header.name)
	start := lookup(entry, header.name)
	if !ok || i == nil || start == nil || !has_numbers(i.value.type) do return
	if bound, ok = coerce(bound, i.value.type); !ok || !has_numbers(bound.type) do return
	last := bound.ast
	from, to := interval_of(start.value), interval_of(bound)
	if header.goes_up {
		last = add(last, int_const(i64(header.is_included) - header.shift))
		overflows := less(big_number(limits_of(type_int).high - i128(header.shift)), start.value.ast)
		if from.high <= limits_of(type_int).high - i128(header.shift) {
			overflows = false_formula
			i.value = with_interval(i.value, {from.low, max(from.high, to.high + i128(header.is_included) - i128(header.shift))})
		}
		is_in_order := from.high <= to.low + i128(header.is_included) - i128(header.shift)
		assume(state, or(overflows, and(at_most(start.value.ast, i.value.ast), at_most(i.value.ast, last) if is_in_order else or(at_most(i.value.ast, last), equal(i.value.ast, start.value.ast)))))
	} else {
		if header.is_included do last = sub(last, int_const(1))
		i.value = with_interval(i.value, {min(from.low, to.low - i128(header.is_included)), from.high})
		assume(state, and(at_most(i.value.ast, start.value.ast), or(at_most(last, i.value.ast), equal(i.value.ast, start.value.ast))))
	}
}

// In an invariant 'result' is what will be returned at the end. Nothing is known about it, so what is proved is true for any result, and at a
// return it is true for this one.
eventual_result :: proc(state: ^State) -> ^Value {
	if verifier.eventual == nil {
		somewhere := state^
		verifier.eventual = new_clone(fresh(&somewhere, "eventually", verifier.theorem.result.type))
	}
	return verifier.eventual
}

evaluate_candidate :: proc(candidate: Loop_Candidate, state: ^State, entry: []Binding) -> (condition: Term, ok: bool) {
	be_quiet()
	verifier.clause_has_facts = false
	if candidate.record != "" {
		value := lookup(state.env[:], candidate.record)
		return type_invariant(value.value) if value != nil else nil, value != nil
	}
	if candidate.walker != "" {
		now, before := lookup(state.env[:], candidate.walker), lookup(entry, candidate.walker)
		if now == nil || before == nil do return
		return at_most(depth_of(now.value), depth_of(before.value)), true
	}
	if candidate.memory.kind != .None do return about_memory(candidate.memory, state.env[:], entry)
	scope := scope_of(state)
	labels := slice.clone_to_dynamic(scope.labels)
	append(&labels, Label{"#loop", entry})
	scope.labels = labels[:]
	if candidate.returned.is_known do scope.result = result_after(candidate.returned, state) or_return
	else if candidate.is_eventual do scope.result = eventual_result(state)
	value := evaluate_node(candidate.clause, &scope) or_return
	return value.ast, value.kind == .Bool
}

check_candidates :: proc(candidates: []Loop_Candidate, state: ^State, entry: []Binding, kind: Goal_Kind) {
	for candidate in candidates {
		condition, ok := evaluate_candidate(candidate, state, entry)
		path := state.path
		if candidate.walker != "" do for fact in verifier.depth_facts do assume(state, fact)
		add_candidate_check(state, candidate.candidate, condition if ok else false_formula, kind, verifier.clause_has_facts)
		state.path = path
	}
}

assume_candidates :: proc(candidates: []Loop_Candidate, state: ^State, entry: []Binding) {
	for candidate in candidates {
		condition, ok := evaluate_candidate(candidate, state, entry)
		if ok do assume(state, implies(verifier.candidates[candidate.candidate].guard, condition))
	}
}
