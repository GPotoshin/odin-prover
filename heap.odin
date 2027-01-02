package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "z3"

// A tagged node is a location, not the tree obtained by following all
// of its pointers. The pointer datatype is nil | address(Zahl). Each
// mutable field has one versioned column indexed by the address.
// Environment snapshots therefore capture the whole heap for old/at.
Heap_Column :: struct {
	name, field: string,
	type: ^Type,
}

heap_pointer :: proc(t: ^Type) -> bool {
	return t != nil && t.kind == .Pointer && len(t.record.heap_fields) != 0
}

leads_to_a_node :: proc(type: ^Type, outer: ^Enclosing_Type = nil) -> bool {
	if type == nil do return false
	for at := outer; at != nil; at = at.outer do if at.type == type do return false
	here := Enclosing_Type{type, outer}
	if heap_pointer(type) || leads_to_a_node(type.element, &here) || leads_to_a_node(type.key, &here) do return true
	if type.record != nil do for field in type.record.fields do if leads_to_a_node(field.type, &here) do return true
	for param in type.params do if leads_to_a_node(param, &here) do return true
	return false
}

// A node comes in from outside, or it is made here. Everything else has nothing to do with the heap, whatever there is in its package.
can_reach_nodes :: proc(theorem: ^Theorem) -> bool {
	if len(verifier.heap_columns) == 0 do return false
	can :: proc(theorem: ^Theorem) -> bool {
		if len(theorem.changed_ghosts) > 0 || leads_to_a_node(theorem.result.type) do return true
		for list in ([][]Param{theorem.params, theorem.results}) do for param in list do if leads_to_a_node(param.type) do return true
		return false
	}
	for used in theorem.runs do if can(used) || len(used.variables) > 0 do return true
	return can(theorem)
}

// Does a lemma look at the fields of a node, or does it have a pred that does?
is_about_heap :: proc(lemma: ^Pred) -> bool {
	for _, i in lemma.types do if is_into_heap(lemma, i) do return true
	return false
}

// A lemma is proved for every heap, and used for the one that there is.
heap_in :: proc(env: []Binding) -> []Binding {
	columns: [dynamic]Binding
	for c in verifier.heap_columns do if found := find_ghost(env, c.name); found != nil do append(&columns, found^)
	return columns[:]
}

heap_column :: proc(r: ^Record, name: string) -> string {
	return fmt.tprintf("#heap.%s.%s", r.name, name)
}

register_heap :: proc(r: ^Record) -> bool {
	add_column :: proc(name, field: string, elem: ^Type) {
		for c in verifier.heap_columns do if c.name == name do return
		append(&verifier.heap_columns, Heap_Column{strings.clone(name), field, unique_type({kind = .Map, element = elem})})
	}
	for field in r.fields {
		t := field.type
		if t.kind == .Slice do t = t.element
		if t.kind == .Pointer && (t.record == r || t.record.is_heap && field.type.kind != .Slice) do continue
		// A column can have all that leads to nothing else. In a slice there is only the node itself.
		if field.type.kind == .Slice || has_inside(t, {.Pointer, .Slice, .Map, .Union, .Unknown, .Procedure}) {
			r.unsupported_field = field.name
			r.unsupported_why = fmt.aprintf("in a struct with the tag `verif:\"heap\"` a pointer can only lead to a struct with this tag, and '%s' has none" if t.kind == .Pointer else "a struct with the tag `verif:\"heap\"` can't have a '%s' in it", t.record.name if t.kind == .Pointer else text_of_type(field.type))
			return false
		}
	}
	r.heap_fields = r.fields
	r.fields = make([]Param, 1)
	r.fields[0] = {"#address", type_zahl}
	for field in r.heap_fields {
		if field.type.kind != .Slice {
			key := heap_column(r, field.name)
			add_column(key, field.name, field.type)
			if field.type == type_bool do append(&verifier.heap_columns, Heap_Column{false_count_name(key), field.name, type_nat})
			continue
		}
		// Header rebinding is unsupported. Different headers can start
		// at different offsets in the same store, including partial overlap.
		add_column(heap_column(r, field.name), "", type_zahl)
		add_column(heap_column(r, length_name(field.name)), "", type_int)
		add_column(heap_column(r, "#cells"), "#cells", field.type.element)
	}
	append(&verifier.heap_columns, Heap_Column{strings.clone(heap_column(r, NEXT)), NEXT, type_zahl})
	return true
}

/*
new(Node) and new_clone(Node{key = 3})

#next is the address that the next node gets. Everything that somebody can have a pointer to is before it, so the new one is none of these. That is only
said where there is a new one: about what the variables, the parameters and the nodes of the heap have then, and about what they had at the beginning.
*/
NEXT :: "#next"

// The names of numbers among the columns. Nobody writes to them by himself.
is_heap_number :: proc(name: string) -> bool { return strings.has_suffix(name, "#false") || strings.has_suffix(name, NEXT) }

// The cells of slices have an index of their own, and no new ones are made.
next_name :: proc(column: string) -> string { return fmt.tprintf("%s%s", column[:strings.last_index_byte(column, '.')+1], NEXT) if !strings.has_suffix(column, "#cells") else "" }

next_node_of :: proc(env: []Binding, column: string) -> Term {
	next := find_ghost(env, next_name(column))
	return next.value.ast if next != nil else nil
}

new_heap_node :: proc(call: ^ast.Call_Expr) -> (record: ^Record) {
	built_in := built_in_called(call)
	if len(verifier.heap_columns) == 0 || len(call.args) == 0 || built_in != "new" && built_in != "new_clone" do return nil
	type := strip_parens(call.args[0])
	if lit, is_literal := type.derived_expr.(^ast.Comp_Lit); is_literal do type = lit.type
	known := type_named(plain_name(type)) if type != nil else nil
	return known.record if known != nil && known.kind == .Record && len(known.record.heap_fields) > 0 else nil
}

make_heap_node :: proc(call: ^ast.Call_Expr, record: ^Record, state: ^State, may_write: bool) -> (pointer: Value, ok: bool) {
	if !may_write do return {}, unsupported(call.pos, "%s in the middle of something else: it needs a name first, so it", quoted(call))
	given := make([]Value, len(record.heap_fields))
	if lit, is_literal := strip_parens(call.args[0]).derived_expr.(^ast.Comp_Lit); is_literal do for element, i in lit.elems {
		at, value := i, element
		if named, is_named := element.derived_expr.(^ast.Field_Value); is_named {
			at, value = -1, named.value
			for field, j in record.heap_fields do if field.name == plain_name(named.field) do at = j
		}
		if at < 0 do return {}, unsupported(element.pos, "%s in a new node", quoted(element))
		given[at] = evaluate_as(value, state, record.heap_fields[at].type, false) or_return
	}
	for field in record.heap_fields do if field.type.kind == .Slice do return {}, unsupported(call.pos, "a new node with a slice in it") // see register_heap()
	next := find_ghost(state.env[:], heap_column(record, NEXT))
	if next == nil do return {}, unsupported(call.pos, "a new node without a heap")
	address := next.value.ast
	before := slice.clone(state.env[:])
	for env in ([][]Binding{before, verifier.entry}) do assume(state, all_are_before(env, record, address))
	for field, i in record.heap_fields {
		value := given[i] if given[i].type != nil else zero(field.type)
		column := find_ghost(state.env[:], heap_column(record, field.name))
		path := []Step{{index = address}}
		value, ok = coerce(value, value_of_target(column.value, path).type)
		if !ok do return {}, unsupported(call.pos, "a new node with a '%s' of another type", field.name)
		column.value = with_change(column.value, path, value)
		if field.type == type_bool do count_heap_write(state, column.name, true_formula, value.ast)
	}
	next.value.ast = add(address, int_const(1))
	assume(state, older_nodes_keep_their_sets(before, state.env[:], record, address))
	return make_struct(type_of_pointer(record), {{type = type_zahl, ast = address}}), true
}

all_are_before :: proc(env: []Binding, record: ^Record, next: Term) -> Term {
	facts := true_formula
	for binding in env do if binding.ghost_type == nil && binding.value.ast != nil do facts = and(facts, is_before(binding.value, record, next))
	if own := find_ghost(env, heap_column(record, NEXT)); own != nil do facts = and(facts, at_most(own.value.ast, next))
	for other in verifier.records_in_order do for field in other.heap_fields do if field.type.kind != .Slice && points_to(field.type, record) {
		column, own := find_ghost(env, heap_column(other, field.name)), find_ghost(env, heap_column(other, NEXT))
		if column == nil || own == nil do continue
		if other != record do for binding in env do if binding.ghost_type == nil && binding.value.ast != nil do facts = and(facts, is_before(binding.value, other, own.value.ast))
		all := column.value.ast
		for is_operation(all, z3.OP_STORE) {
			facts = and(facts, is_before({type = field.type, ast = argument(all, 2)}, record, next))
			all = argument(all, 0)
		}
		at := fresh_constant("node", int_sort)
		one := element_at(all, at)
		if allowed_in_pattern(one) do facts = and(facts, for_all({at}, {pattern(one)}, implies(less(at, own.value.ast), is_before({type = field.type, ast = one}, record, next))))
	}
	return facts
}

points_to :: proc(type: ^Type, record: ^Record, depth := 0) -> bool {
	if heap_pointer(type) do return type.record == record
	if type == nil || depth > 4 do return false
	#partial switch type.kind {
	case .Record, .Pointer: for field in type.record.fields do if points_to(field.type, record, depth + 1) do return true
	case .Slice, .Array: return points_to(type.element, record, depth + 1)
	}
	return false
}

is_before :: proc(value: Value, record: ^Record, next: Term, depth := 0) -> Term {
	if !points_to(value.type, record) || depth > 4 do return true_formula
	if heap_pointer(value.type) do return or(is_nil(value), less(heap_address(value), next))
	#partial switch value.kind {
	case .Record, .Pointer:
		facts := true_formula
		for _, i in value.record.fields do facts = and(facts, is_before(get_field(value, i), record, next, depth + 1))
		return facts if value.kind == .Record else or(is_nil(value), facts)
	case .Slice, .Array:
		i := fresh_constant("i", int_sort)
		one := element_at(value.ast, i)
		if allowed_in_pattern(one) do return for_all({i}, {pattern(one)}, is_before(element_of(value, i), record, next, depth + 1))
	}
	return true_formula
}

/*
With 'requires is_tree(l)' the tree l is still one after n := new(Node) and n.left = l: such a pred only sees what its pointers lead to, and no older
node leads to the new one. For Z3 that would be a proof by induction. It is wrong as soon as an older node leads there, so that is a condition.
*/
older_nodes_keep_their_sets :: proc(before, after: []Binding, record: ^Record, address: Term, is_certain := true) -> Term {
	facts := true_formula
	search: for pred in verifier.preds do if pred.is_set && pred.declaration != nil && !pred.failed && len(pred.group) == 1 && len(pred.columns) > 0 && len(pred.uses) == 1 && !has_quantifier(pred.body) {
		count := len(pred.params) - len(pred.columns)
		variables := make([]Term, count)
		is_older := true_formula
		for type, i in pred.param_types[:count] {
			variables[i] = fresh_constant(pred.params[i], sort_of(type))
			if has_inside(type, {.Pointer}) && !has_only_nodes(type) do continue search
			is_older = and(is_older, is_before(variable_value(type, variables[i]), record, address))
		}
		old, new := slice.clone_to_dynamic(variables), slice.clone_to_dynamic(variables)
		leads_back, is_changed := true_formula, false
		for name in pred.columns {
			if !strings.has_prefix(name, heap_column(record, "")) || strings.has_suffix(name, "#cells") do continue search
			was, is := find_ghost(before, name), find_ghost(after, name)
			if was == nil || is == nil do continue search
			is_changed ||= was.value.ast != is.value.ast
			append(&old, was.value.ast)
			append(&new, is.value.ast)
			type := type_of_column(name).element
			if !has_inside(type, {.Pointer}) do continue
			if !heap_pointer(type) do continue search
			node := fresh_constant("node", int_sort)
			one := element_at(was.value.ast, node)
			leads_back = and(leads_back, for_all({node}, {}, implies(less(node, address), is_before({type = type, ast = one}, record, address))))
		}
		if !is_changed do continue
		for declaration in versions_of(pred) {
			a, b := apply(declaration, ..old[:]), apply(declaration, ..new[:])
			fact := for_all(variables, {pattern(a), pattern(b)}, implies(is_older, equal(a, b)))
			facts = and(facts, fact if is_certain else implies(leads_back, fact))
		}
	}
	return facts
}

// Everything that is_before() looks at, and nothing that it leaves out. A node of another kind doesn't matter: the pred only reads the columns of this one.
has_only_nodes :: proc(type: ^Type) -> bool {
	if heap_pointer(type) do return true
	if type.kind != .Record && type.kind != .Pointer do return !has_inside(type, {.Pointer})
	for field in type.record.fields do if has_inside(field.type, {.Pointer}) && !heap_pointer(field.type) do return false
	return true
}

// The address that new() gave, as it is written in the variable
is_new_address :: proc(address: Term) -> bool {
	address := simplified(address)
	if is_operation(address, z3.OP_ADD) && argument_count(address) == 2 {
		_, is_number := known_number(argument(address, 0))
		address = argument(address, 1 if is_number else 0)
	}
	return is_application(address) && argument_count(address) == 0 && strings.contains(string(z3.get_symbol_string(z3_context, z3.get_decl_name(z3_context, function_of(address)))), NEXT)
}

// What a modifies says about a column is only about the nodes that were there before.
or_of_new_node :: proc(state: ^State, column: Binding, after: Value, next: Term) -> Value {
	all := fresh(state, column.name, column.value.type)
	at := fresh_constant("node", int_sort)
	assume(state, for_all({at}, {pattern(element_at(all.ast, at))}, implies(less(at, next), equal(element_at(all.ast, at), element_at(after.ast, at)))))
	return all
}

heap_address :: proc(pointer: Value) -> Term {
	return get_field(pointer, 0).ast
}

heap_member :: proc(pointer: Value, name: string) -> ^Type {
	if heap_pointer(pointer.type) do for field in pointer.record.heap_fields do if field.name == name do return field.type
	return nil
}

heap_read :: proc(env: []Binding, pointer: Value, name: string) -> (value: Value, ok: bool) {
	column := lookup(env, heap_column(pointer.record, name))
	if column == nil do return
	t := column.value.type.element
	return as_int({type = t, ast = element_at(column.value.ast, heap_address(pointer))}), true
}

// Slice fields can be indexed and measured. A detached snapshot must
// never escape to code that might keep using it after another write.
heap_span :: proc(env: []Binding, owner: Value, name: string) -> (span: Value, ok: bool) {
	t := heap_member(owner, name)
	if t == nil || t.kind != .Slice do return
	base := heap_read(env, owner, name) or_return
	n := heap_read(env, owner, length_name(name)) or_return
	cells := lookup(env, heap_column(owner.record, "#cells"))
	if cells == nil do return
	return {type = t, ast = cells.value.ast, len = length_if(is_length(n.ast), n.ast), special = base.ast}, true
}

heap_slot :: proc(span: Value, index: Term) -> Term { return add(span.special.(Term), index) }

heap_span_in_code :: proc(expr: ^ast.Expr, state: ^State) -> (span: Value, ok: bool) {
	if len(verifier.heap_columns) == 0 do return
	field := strip_parens(expr).derived_expr.(^ast.Selector_Expr) or_return
	if !heap_slice_name(field.field.name) do return
	owner := evaluate(field.expr, state) or_return
	span = heap_span(state.env[:], owner, field.field.name) or_return
	has_to_hold(state, not(is_nil(owner)), field.pos.line, "a pointer is nil at its slice field")
	return span, true
}

heap_slice_name :: proc(name: string) -> bool {
	for r in verifier.records_in_order do for field in r.heap_fields do if field.name == name && field.type.kind == .Slice do return true
	return false
}

heap_span_in_clause :: proc(node: ^Ast_Node, scope: ^Scope) -> (span: Value, ok: bool) {
	if len(verifier.heap_columns) == 0 || node.type != .Field || !heap_slice_name(node.text) do return
	owner := evaluate_node(first(node), scope) or_return
	return heap_span(scope.env, owner, node.text)
}

// Is there a part of a node that has such a field too?
is_field_in_column :: proc(name: string) -> bool {
	has :: proc(type: ^Type, name: string, depth := 0) -> bool {
		if depth > 5 do return true
		if type.kind == .Array do return has(type.element, name, depth + 1)
		if type.kind == .Record do for field in type.record.fields do if field.name == name || has(field.type, name, depth + 1) do return true
		return false
	}
	for c in verifier.heap_columns do if c.type.kind == .Map && has(c.type.element, name) do return true
	return false
}

// Evaluate the address once, before the RHS, just as for a[i].
// Return the column binding and the absolute slot for the existing
// assignment machinery. Never mutate the pointer binding itself.
heap_target :: proc(lhs: ^ast.Expr, state: ^State) -> (column: ^Binding, index: Term, ok: bool) {
	if len(verifier.heap_columns) == 0 do return nil, nil, true
	#partial switch e in strip_parens(lhs).derived_expr {
	case ^ast.Selector_Expr:
		candidate := false
		for c in verifier.heap_columns do candidate ||= c.field == e.field.name
		if !candidate do break
		owner := evaluate(e.expr, state) or_return
		if !heap_pointer(owner.type) do break
		if t := heap_member(owner, e.field.name); t == nil || t.kind == .Slice do return nil, nil, unsupported(e.pos, "replacing a heap slice")
		has_to_hold(state, not(is_nil(owner)), e.pos.line, fmt.tprintf("a pointer is nil at its field '%s'", e.field.name))
		column, index = lookup(state.env[:], heap_column(owner.record, e.field.name)), heap_address(owner)
	case ^ast.Index_Expr:
		span, found := heap_span_in_code(e.expr, state)
		if !found do break
		slot := checked_index(e, span.len, state) or_return
		column, index = lookup(state.env[:], heap_column(span.element.record, "#cells")), heap_slot(span, slot)
	}
	if index != nil && column == nil do return nil, nil, unsupported(lhs.pos, "a heap store without an active heap")
	return column, index, true
}

// A finite heap admits a rank for graph traversals even when the edges
// form cycles. Count live locations where one boolean field is false.
// No allocation, deallocation or whole-node replacement is modeled.
// Each store changes the count by the difference of two indicators.
false_count_name :: proc(column: string) -> string { return fmt.aprintf("%s#false", column) }

count_heap_write :: proc(state: ^State, name: string, before, after: Term) {
	count := find_ghost(state.env[:], false_count_name(name))
	if count == nil do return
	one, zero := int_const(1), int_const(0)
	delta := sub(if_then_else(before, one, zero), if_then_else(after, one, zero))
	count.value.ast = add(count.value.ast, delta)
	assume(state, at_most(zero, count.value.ast))
}

// Loop havoc and procedure frames use the direct call graph in
// find_changes. An indirect callee cannot silently enlarge that frame.
check_heap_call :: proc(callee, direct: ^Theorem, call: ^ast.Call_Expr) -> bool {
	for c in verifier.heap_columns do if callee.changed_ghosts[c.name] && (direct == nil || !direct.changed_ghosts[c.name]) {
		return unsupported(call.pos, "an indirect call that writes the heap")
	}
	return true
}
