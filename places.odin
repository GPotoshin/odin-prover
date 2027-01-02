package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"

/*
p := &x, s := a[1:4] and 'using v' copy nothing. They are another name for a place that a variable has already:

	p := &grid[y].x		the variable grid, in there the element y, and in that one the field x
	s := a[1:4]		the variable a, its elements from 1 on
	using v			x is the field x of the variable v

So p^ = 1 is a change of grid, and after each change of a variable all other names for something in it get their value again, see
change_place(). Nobody has to ask then how old a value is.

That only works while everybody knows what the name stands for. So such a pointer can be read, written, passed on and given another name, but
it can't get into a struct, and it can't be returned, unless it is the only one to something new.
*/

Place :: struct {
	variable: int, // where it is in the environment. Before the name for it, so that it never is gone earlier.
	path:     []Step,
	low:      Term, // where a slice begins in there, or nil if it isn't one
	is_name:  bool, // the value itself, and not a pointer to it
	is_new:   bool, // nobody else has it, like new(T)
}

NEW :: "#new"
SHARED :: "#shared" // a slice that something else has too

// The value that a place has now, as what the name for it is: a pointer, a slice or the value itself
value_there :: proc(env: []Binding, place: ^Place, length: Term) -> (value: Value) {
	whole := value_of_target(env[place.variable].value, place.path)
	switch {
	case place.is_name:    value = whole
	case place.low != nil: value = part_of_slice(as_slice(whole), place.low, add(place.low, length)); value.len = length
	case:                  value = pointer_to(whole) or_else {}
	}
	value.special = place
	return
}

as_slice :: proc(value: Value) -> Value {
	if value.kind != .Array do return value
	return {type = unique_type({kind = .Slice, element = value.type.element}), ast = value.ast, len = int_const(i64(value.length)), memory = int_const(IN_ARRAYS), is_loose = true}
}

// For what is evaluated a slice is what it always is, and where it begins is a number.
as_expression :: proc(value: Value) -> Value {
	place, is_place := value.special.(^Place)
	if !is_place do return value
	value := value
	value.special = place.low if place.low != nil else nil
	return value
}

change_variable :: proc(state: ^State, position: int, value: Value) {
	state.env[position].value = value
	tell_the_others(state, position)
}

// 'written' is what of it is written, if that isn't all of it.
change_place :: proc(state: ^State, place: Place, value: Value, line: int, written: ..Region) {
	if len(written) == 0 do must_be_allowed(state, in_place(place), line)
	for region in written do must_be_allowed(state, region, line)
	whole := state.env[place.variable].value
	value := value
	if inside := value_of_target(whole, place.path); inside.kind == .Array && value.kind == .Slice do value = {type = inside.type, ast = value.ast}
	change_variable(state, place.variable, with_change(whole, place.path, value))
}

tell_the_others :: proc(state: ^State, position: int) {
	for &binding, i in state.env do if place, is_place := binding.value.special.(^Place); is_place && i > position && place.variable == position {
		binding.value = value_there(state.env[:], place, binding.value.len)
	}
}

// After an append() or a new slice in the same place nobody knows if it still is the same memory. If a whole struct gets another value then
// what is in its slices is somewhere else, but its fields are where they were.
forget_places_in :: proc(state: ^State, position: int, path: []Step = nil) {
	whole := state.env[position].value
	for &binding, i in state.env do if place, is_place := binding.value.special.(^Place); is_place && i > position && place.variable == position && (len(place.path) > len(path) || place.low != nil) {
		is_there := len(place.path) >= len(path)
		for step, j in path do is_there &&= step == place.path[j] || step.index != nil
		if !is_there do continue
		if whole.kind == .Record && !is_map(whole) {
			if _, at := slice_with(whole, place.path); place.low == nil && at < 0 do continue
		}
		binding.value = fresh(state, binding.name, binding.value.type, binding.value.len)
		binding.value.special = &gone
	}
}

/*
Every slice, dynamic array and map has one variable that owns it, and all other names for it are places in that one. So these two aren't copies:

	a, b = b, a		each of them gets what the other one had, with all the other names for it
	x = y			x owns it now. If x is declared before y then y is only another name for it. A dynamic array has its length in the variable,
				so nobody may use y any more.
*/
exchange :: proc(statement: ^ast.Assign_Stmt, state: ^State) -> (is_one: bool) {
	count := len(statement.lhs)
	if count < 2 || len(statement.rhs) != count || statement.op.kind != .Eq do return
	to, from, values := make([]int, count), make([]int, count), make([]Value, count)
	for i in 0..<count {
		to[i], from[i] = lookup_position(state.env[:], plain_name(statement.lhs[i])), lookup_position(state.env[:], plain_name(statement.rhs[i]))
		if slice.contains(to[:i], to[i]) || !is_owner(state, from[i]) do return
		values[i] = state.env[from[i]].value
	}
	for position in from do if !slice.contains(to, position) do return
	for position, i in to do state.env[position].value = values[i]
	rename_places(state, from, to)
	return true
}

take_over :: proc(statement: ^ast.Assign_Stmt, state: ^State) -> (is_one: bool) {
	if len(statement.lhs) != 1 || len(statement.rhs) != 1 || statement.op.kind != .Eq do return
	name := plain_name(statement.rhs[0])
	to, from := lookup_position(state.env[:], plain_name(statement.lhs[0])), lookup_position(state.env[:], name)
	if to == from || !is_owner(state, from) || to < len(verifier.theorem.params) || state.env[to].ghost_type != nil do return
	if known, is_place := state.env[to].value.special.(^Place); is_place && known.is_name do return
	value := state.env[from].value
	is_slice := value.kind == .Slice && !value.is_dynamic
	if is_slice && value.memory == int_const(IN_ARRAYS) do return // a literal in a loop, which is the same memory in the next round
	if state.env[to].value.type != value.type || is_slice && from < to do return // then x can be a name for y, as always
	for later in find_all(verifier.theorem.lit.body, ^ast.Defer_Stmt) do if deleted_by(later.stmt) == name do return // and with it what x has
	forget_places_in(state, to)
	state.env[to].value = value
	rename_places(state, {from}, {to})
	if is_slice do state.env[from].value = named_place({variable = to, low = int_const(0)}, state, value.len)
	else {
		state.env[from].value = fresh(state, name, value.type)
		state.env[from].value.special = &gone
	}
	return true
}

is_owner :: proc(state: ^State, position: int) -> bool {
	if position < len(verifier.theorem.params) || state.env[position].ghost_type != nil do return false
	value := state.env[position].value
	return value.type != nil && value.special == nil && (value.kind == .Slice || is_map(value) && value.kind == .Record)
}

// A name can't be there longer than what it is for.
rename_places :: proc(state: ^State, from, to: []int) {
	for &binding, i in state.env do if place, is_place := binding.value.special.(^Place); is_place do for position, j in from do if position == place.variable {
		renamed := new_clone(place^)
		renamed.variable = to[j]
		binding.value.special = renamed if to[j] < i else &gone
		break
	}
}

gone := Place{variable = -1}
is_gone :: proc(value: Value) -> bool { place, is_place := value.special.(^Place); return is_place && place.variable < 0 }

// What an expression stands for, if it is a variable or a part of one. Whoever evaluates it says what has to hold for that.
place_of :: proc(expression: ^ast.Expr, state: ^State) -> (place: Place, ok: bool) {
	be_quiet()
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Ident:
		position := lookup_position(state.env[:], e.name)
		if position < 0 || state.env[position].ghost_type != nil do return
		known, is_other := state.env[position].value.special.(^Place)
		return known^ if is_other else {variable = position}, !is_other || known.variable >= 0
	case ^ast.Unary_Expr:
		if e.op.kind != .And do return
		if other := lookup(state.env[:], plain_name(e.expr)); other != nil do if known, is_other := other.value.special.(^Place); is_other && !known.is_name do return // a pointer to a pointer
		return place_of(e.expr, state)
	case ^ast.Deref_Expr: return place_of(e.expr, state)
	case ^ast.Call_Expr:
		_, is_type := strip_parens(e.expr).derived_expr.(^ast.Array_Type)
		if is_type && len(e.args) == 1 do return place_of(e.args[0], state)
	case ^ast.Slice_Expr:
		place = place_of(e.expr, state) or_return
		low := int_value(int_const(0)) if e.low == nil else evaluate_kind(e.low, state, .Int) or_return
		place.low = low.ast if place.low == nil else simplified(add(place.low, low.ast))
		place.is_name, place.is_new = false, false
		return place, true
	case ^ast.Index_Expr:
		place = place_of(e.expr, state) or_return
		whole := value_of_target(state.env[place.variable].value, place.path)
		if whole.kind != .Array && whole.kind != .Slice do return
		index := position_in(whole.type, evaluate(e.index, state) or_return) or_return
		return inside_of(place, {index = index if place.low == nil else add(place.low, index)}), true
	case ^ast.Selector_Expr:
		place = place_of(e.expr, state) or_return
		whole := value_of_target(state.env[place.variable].value, place.path)
		if at, one := component_named(whole.type, e.field.name); one do return inside_of(place, {index = int_const(i64(at))}), true
		if !has_fields(whole.type) do return // everything behind a pointer stays as it is
		if owner := promoted_by(whole.record, e.field.name); owner >= 0 {
			place = inside_of(place, {field = owner})
			whole = get_field(whole, owner)
			if !has_fields(whole.type) do return
		}
		field := find_field(whole.record, e.field.name)
		return inside_of(place, {field = field}), field >= 0
	}
	return
}

inside_of :: proc(place: Place, step: Step) -> Place {
	path := make([]Step, len(place.path) + 1)
	copy(path, place.path)
	path[len(place.path)] = step
	return {variable = place.variable, path = path, is_new = place.is_new}
}

/*
A pointer to a variable of the caller can be nil if the code or a clause asks for that, or if nil is its default value. Then its binding knows when
it is, and only a comparison and a call that can get nil may use it without a proof that it isn't. Where nobody asks it is as if there was a
'requires p != nil': a call has to give a variable.
*/
can_get_nil :: proc(theorem: ^Theorem, pointer: string, field: ^ast.Field) -> bool {
	for clause in theorem.spec.clauses do if clause.type == .Requires && clause.prop != nil do for part in conjuncts_of_node(clause.prop) {
		if part.id == .Neq && first(part).text == pointer && last(part).text == "nil" do return false
	}
	if field.default_value != nil && plain_name(field.default_value) == "nil" do return true
	for clause in clauses_of(theorem) do if clause.prop != nil do for node in nodes_in(clause.prop) do if node.id == .Eq || node.id == .Neq {
		if first(node).text == pointer && last(node).text == "nil" || first(node).text == "nil" && last(node).text == pointer do return true
	}
	names := make([dynamic]string, context.temp_allocator)
	append(&names, pointer)
	for i := 0; i < len(names); i += 1 {
		for e in find_all(theorem.lit.body, ^ast.Binary_Expr) do if e.op.kind == .Cmp_Eq || e.op.kind == .Not_Eq {
			if plain_name(e.left) == names[i] && plain_name(e.right) == "nil" || plain_name(e.left) == "nil" && plain_name(e.right) == names[i] do return true
		}
		rename :: proc(names: ^[dynamic]string, name: string, to, from: []^ast.Expr) { // q := p is the same pointer
			for other, i in to do if i < len(from) && plain_name(from[i]) == name && !slice.contains(names[:], plain_name(other)) do append(names, plain_name(other))
		}
		for s in find_all(theorem.lit.body, ^ast.Value_Decl) do rename(&names, names[i], s.names, s.values)
		for s in find_all(theorem.lit.body, ^ast.Assign_Stmt) do rename(&names, names[i], s.lhs, s.rhs)
	}
	return false
}

// Nothing if it isn't a pointer to a variable
is_nil_here :: proc(state: ^State, pointer: string) -> Term {
	known := lookup(state.env[:], pointer)
	if known == nil do return nil
	is_nil := known.is_nil
	if place, is_other := known.value.special.(^Place); is_other && !known.is_of_caller && !place.is_name {
		is_nil = state.env[place.variable].is_nil if place.variable >= 0 && len(place.path) == 0 else nil // q := p
		if is_nil == nil do return false_formula // q := &x
	}
	if is_nil == nil || is_nil == false_formula do return is_nil
	return false_formula if slice.contains(conjuncts(state.path)[:], not(is_nil)) else is_nil // the code can have asked already
}

must_not_be_nil :: proc(state: ^State, pointer: string, line: int) {
	if is_nil := is_nil_here(state, pointer); is_nil != nil && is_nil != false_formula do has_to_hold(state, not(is_nil), line, fmt.tprintf("the pointer '%s' is nil", pointer))
}

has_index :: proc(path: []Step) -> bool { for step in path do if step.index != nil do return true; return false }

// Is it a pointer to something that a variable has? p, &x and &a[i].x are, and what is behind it is at this place.
pointed_at :: proc(expression: ^ast.Expr, state: ^State) -> (place: Place, ok: bool) {
	address, is_address := strip_parens(expression).derived_expr.(^ast.Unary_Expr)
	if is_address && address.op.kind == .And do place = place_of(address, state) or_return
	else {
		name := plain_name(expression)
		position := lookup_position(state.env[:], name)
		if name == "" || position < 0 do return
		known, is_other := state.env[position].value.special.(^Place)
		if !(is_other && !known.is_name && known.low == nil && known.variable >= 0) && !is_variable_of_caller(name, state) do return
		place = known^ if is_other else Place{variable = position}
	}
	return place, value_of_target(state.env[place.variable].value, place.path).kind != .Slice
}

// p := &x, q := p, s := a[1:4], s := a. Everything that has to hold for them is said here.
another_name :: proc(name: string, expression: ^ast.Expr, state: ^State) -> (value: Value, is_one, ok: bool) {
	source := strip_parens(expression)
	place: Place
	#partial switch e in source.derived_expr {
	case ^ast.Unary_Expr:
		if e.op.kind != .And do return {}, false, true
		if _, is_literal := strip_parens(e.expr).derived_expr.(^ast.Comp_Lit); is_literal do return new_place(evaluate(e.expr, state) or_return, state), true, true
		inside := evaluate(e.expr, state) or_return
		if inside.kind == .Slice && !inside.is_dynamic do return {}, false, true
		is_variable: bool
		if place, is_variable = place_of(e.expr, state); !is_variable { // behind a pointer to something that nobody changes
			value, ok = pointer_to(inside)
			return value, true, ok || unsupported(e.pos, "%s", quoted(e))
		}
		if first := state.env[place.variable]; place.variable < len(verifier.theorem.params) && first.value.kind != .Slice && !verifier.theorem.changed[first.name] do return {}, false, unsupported(e.pos, "the address of a parameter")
		place.is_name = inside.kind == .Slice // a pointer to a dynamic array is used like the array
	case ^ast.Call_Expr:
		// If somebody changes what is behind it then it is a variable, and else a value like all others.
		built_in := built_in_called(e)
		if built_in != "new" && built_in != "new_clone" || len(e.args) < 1 || verifier.theorem.lit == nil || !writes_through(verifier.theorem.lit, name) || new_heap_node(e) != nil do return {}, false, true
		inside := zero(read_type(e.args[0], e.pos) or_return) if built_in == "new" else evaluate(e.args[0], state) or_return
		return new_place(with_default_type(inside, e.args[0]) or_return, state), true, true
	case ^ast.Ident:
		variable := lookup(state.env[:], e.name)
		if variable == nil || variable.ghost_type != nil do return {}, false, true
		if known, is_other := variable.value.special.(^Place); is_other && !known.is_name {
			if known.variable < 0 do return {}, false, unsupported(e.pos, ABOUT_GONE, e.name)
			return variable.value, true, true
		}
		place = place_of(e, state) or_return
		is_slice := variable.value.kind == .Slice && !variable.value.is_dynamic && !variable.value.is_loose
		if !is_slice && (!is_variable_of_caller(e.name, state) || is_package_variable(e.name)) do return {}, false, true
		if is_slice do place.low = int_const(0)
		return named_place(place, state, variable.value.len), true, true
	case ^ast.Slice_Expr:
		is_variable: bool
		place, is_variable = place_of(e, state)
		whole := value_of_target(state.env[place.variable].value, place.path) if is_variable else {}
		if !is_variable || whole.kind != .Array && whole.kind != .Slice || whole.is_loose do return {}, false, true
		part := evaluate(e, state) or_return
		return named_place(place, state, part.len), true, true
	case ^ast.Selector_Expr, ^ast.Index_Expr:
		if verifier.defining != nil do return {}, false, true
		inside := evaluate(source, state) or_return
		if inside.kind != .Slice do return {}, false, true
		is_variable: bool
		if place, is_variable = place_of(source, state); !is_variable { // then this is the variable for it
			append(&state.env, Binding{name = SHARED, value = inside})
			place = {variable = len(state.env) - 1}
		}
		place.low = int_const(0)
		return named_place(place, state, inside.len), true, true
	case: return {}, false, true
	}
	return named_place(place, state), true, true
}

ABOUT_GONE :: "'%s', which may point to memory that isn't used any more,"

named_place :: proc(place: Place, state: ^State, length: Term = nil) -> Value {
	return value_there(state.env[:], new_clone(place), length)
}

new_place :: proc(value: Value, state: ^State) -> Value {
	append(&state.env, Binding{name = NEW, value = value})
	return named_place({variable = len(state.env) - 1, is_new = true}, state)
}

// Only for reading what is behind it, or for asking if it is nil
evaluate_pointer :: proc(expression: ^ast.Expr, state: ^State) -> (value: Value, ok: bool) {
	if place, is_place := pointed_at(expression, state); is_place && plain_name(expression) != "" && !is_variable_of_caller(plain_name(expression), state) {
		must_not_be_nil(state, plain_name(expression), expression.pos.line)
		value = value_there(state.env[:], &place, nil)
		value.special = nil
		return value, true
	}
	return evaluate(expression, state)
}

// Can both be the same variable? Two elements are different if their numbers are, and that has to be proved.
must_be_apart :: proc(state: ^State, a, b: Place, line: int, what: string) -> (ok: bool) {
	if a.variable != b.variable do return true
	different := false_formula
	for i in 0..<min(len(a.path), len(b.path)) {
		x, y := a.path[i], b.path[i]
		if (x.index == nil) != (y.index == nil) do return
		if x.index == nil && x.field != y.field do return true
		if x.index != nil do different = or(different, not(equal(x.index, y.index)))
	}
	if different == false_formula do return
	must_be_true(state, different, line, step(what))
	return true
}

/*
WHO CAN CHANGE WHAT

A loop or a call forgets what it may change, and that is decided by the names in the code. So this has to know for which variables another name
could stand. It can say too much, never too little.
*/

Other_Name :: struct {
	name, of: string,
	is_copy:  bool, // x := y is only another name for y if y is a pointer or a slice
	field:    string, // "s.items" in x := s.items and for &x in s.items. Then it is only about the elements.
	is_reference: bool,
	is_element, is_inside: bool, // row := rows[y] and 'for &row in rows', and 'for &cell in rows[y]'
}

other_names :: proc(lit: ^ast.Proc_Lit) -> []Other_Name {
	if known, is_known := verifier.other_names[lit]; is_known do return known
	found: [dynamic]Other_Name
	add :: proc(found: ^[dynamic]Other_Name, name, value: ^ast.Expr) {
		if plain_name(name) == "" || plain_name(name) == "_" do return
		source := strip_parens(value)
		_, is_part := source.derived_expr.(^ast.Slice_Expr)
		address, is_address := source.derived_expr.(^ast.Unary_Expr)
		is_address &&= address.op.kind == .And
		if of, field := field_behind(source); field != "" && !is_address do append(found, Other_Name{name = plain_name(name), of = of, field = field})
		else if of := root_name(source); of != "" && (is_part || is_address || plain_name(source) != "" || is_transmuted(source)) do append(found, Other_Name{name = plain_name(name), of = of, is_copy = plain_name(source) != ""})
		else if of != "" do add_element(found, name, source)
	}
	// row[0] = 1 changes rows after row := rows[y] or in 'for row in rows', if it is a slice.
	add_element :: proc(found: ^[dynamic]Other_Name, name, source: ^ast.Expr) {
		source := source
		for {
			if index, is_index := source.derived_expr.(^ast.Index_Expr); is_index do source = strip_parens(index.expr)
			else if selector, is_selector := source.derived_expr.(^ast.Selector_Expr); is_selector && field_of_name(source) == "" do source = strip_parens(selector.expr)
			else do break
		}
		if plain_name(name) != "" && root_name(source) != "" do append(found, Other_Name{name = plain_name(name), of = root_name(source), field = field_of_name(source), is_element = true})
	}
	has_index_in :: proc(expression: ^ast.Expr) -> bool {
		#partial switch e in strip_parens(expression).derived_expr {
		case ^ast.Index_Expr:    return true
		case ^ast.Slice_Expr:    return has_index_in(e.expr)
		case ^ast.Selector_Expr: return has_index_in(e.expr)
		case ^ast.Deref_Expr:    return has_index_in(e.expr)
		}
		return false
	}
	field_of_name :: proc(source: ^ast.Expr) -> string { _, field := field_behind(source); return field }
	if lit != nil && lit.body != nil do for node in nodes_in(lit.body) do #partial switch n in node.derived {
	case ^ast.Value_Decl:  if len(n.names) == len(n.values) do for name, i in n.names do add(&found, name, n.values[i])
	case ^ast.Assign_Stmt: if n.op.kind == .Eq && len(n.lhs) == len(n.rhs) do for name, i in n.lhs do add(&found, name, n.rhs[i])
	case ^ast.Range_Stmt: for value, i in n.vals do if reference, is_reference := value.derived_expr.(^ast.Unary_Expr); !is_reference {
		if i == 0 && value != nil do add_element(&found, value, strip_parens(n.expr))
	} else if root_name(n.expr) != "" {
		_, field := field_behind(n.expr)
		append(&found, Other_Name{name = plain_name(reference.expr), of = root_name(n.expr), field = field, is_reference = true, is_element = true, is_inside = has_index_in(n.expr)})
	}
	}
	verifier.other_names[lit] = found[:]
	return found[:]
}

// s and "s.items" in s.items, &s.items and s.items[1:]
field_behind :: proc(expression: ^ast.Expr) -> (root, field: string) {
	if expression == nil do return
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Unary_Expr: if e.op.kind == .And do return field_behind(e.expr)
	case ^ast.Slice_Expr: return field_behind(e.expr)
	case ^ast.Selector_Expr:
		whole := strip_parens(e.expr)
		if pointer, is_pointer := whole.derived_expr.(^ast.Deref_Expr); is_pointer do whole = strip_parens(pointer.expr)
		if name := plain_name(whole); name != "" do return name, fmt.aprintf("%s.%s", name, e.field.name)
		return field_behind(whole)
	}
	return
}

is_field_of :: proc(expression: ^ast.Expr, name: string) -> bool { root, _ := field_behind(expression); return root == name && name != "" }

// a in &a[i].x and in a[1:4]
root_name :: proc(expression: ^ast.Expr) -> string {
	if expression == nil do return ""
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Ident:         return e.name
	case ^ast.Unary_Expr:    return root_name(e.expr) if e.op.kind == .And else ""
	case ^ast.Slice_Expr:    return root_name(e.expr)
	case ^ast.Index_Expr:    return root_name(e.expr)
	case ^ast.Selector_Expr: return root_name(e.expr)
	case ^ast.Deref_Expr:    return root_name(e.expr)
	case ^ast.Type_Cast:     return root_name(e.expr)
	case ^ast.Call_Expr:     return name_behind(e)
	}
	return ""
}

follow_other_names :: proc(changes: ^Changes, except := "") {
	for again := true; again; {
		again = false
		for other in other_names(verifier.theorem.lit) if verifier.theorem != nil else nil {
			if other.name == except || !changes.names[other.name] && !changes.elements[other.name] && !changes.through[other.name] do continue
			if (other.field != "" || other.is_element) && !other.is_reference && !changes.elements[other.name] && !changes.through[other.name] do continue
			// Does an element of it get another slice?
			key := other.field if other.field != "" else other.of
			is_replaced := changes.lengths[other.name] || !other.is_element && changes.replaced[other.name]
			if other.is_element && other.is_reference do for list in ([3]map[string]bool{changes.fields, changes.longer, changes.deleted}) do for field in list do is_replaced ||= strings.has_prefix(field, fmt.tprintf("%s.", other.name))
			is_replaced &&= !other.is_inside
			if is_replaced do again ||= !changes.replaced[key]
			if is_replaced do changes.replaced[key] = true
			is_deep := other.is_inside || other.is_element && changes.elements[other.name] || changes.deep[other.name]
			if is_deep do again ||= !changes.deep[key]
			if is_deep do changes.deep[key] = true
			if other.is_element && !other.is_reference && other.field == "" {
				again ||= !changes.elements[other.of]
				changes.names[other.of], changes.elements[other.of], changes.is_whole[other.of] = true, true, true
				continue
			}
			if other.field != "" {
				again ||= !changes.contents[other.field]
				changes.names[other.of], changes.elements[other.of], changes.contents[other.field] = true, true, true
				continue
			}
			if other.is_copy {
				again ||= !changes.through[other.of]
				changes.through[other.of] = true
				continue
			}
			again ||= !changes.by_another_name[other.of]
			changes.names[other.of], changes.elements[other.of], changes.is_whole[other.of], changes.by_another_name[other.of] = true, true, true, true
			if changes.resized[other.name] do changes.lengths[other.of], changes.resized[other.of] = true, true
		}
	}
}

// Two ways through the code are only one again if the names stand for the same in both.
is_same_place :: proc(a, b: Value) -> bool {
	x, x_is_one := a.special.(^Place)
	y, y_is_one := b.special.(^Place)
	if !x_is_one && !y_is_one do return true
	if x_is_one != y_is_one || x.variable != y.variable || x.low != y.low || x.is_name != y.is_name || x.is_new != y.is_new || len(x.path) != len(y.path) do return false
	for step, i in x.path do if step != y.path[i] do return false
	return true
}

loop_map_position :: proc(state: State) -> int {
	known := lookup(state.env[:], "#map")
	if known == nil do return -1
	place, is_place := known.value.special.(^Place)
	return place.variable if is_place else -1
}

// The names that are there before a loop say it exactly: p in there can stand for something that has no name, or whose name means something else by now.
add_what_is_behind :: proc(changes: ^Changes, env: []Binding) {
	for binding in env do if place, is_place := binding.value.special.(^Place); is_place && place.variable >= 0 {
		name := binding.name
		if !changes.names[name] && !changes.elements[name] && !changes.through[name] do continue
		of := env[place.variable].name
		changes.behind[place.variable] = true
		changes.names[of], changes.elements[of], changes.is_whole[of], changes.by_another_name[of], changes.deep[of] = true, true, true, true, true
		is_row := len(place.path) > 0 && place.path[len(place.path)-1].index != nil && binding.value.kind == .Slice && !changes.lengths[name]
		if !is_row do changes.replaced[of] = true
		if changes.resized[name] do changes.lengths[of], changes.resized[of] = true, true
	}
}

is_reassigned :: proc(node: ^ast.Node, name: string) -> bool {
	for assignment in find_all(node, ^ast.Assign_Stmt) do for target in assignment.lhs do if plain_name(target) == name do return true
	return false
}

// Whoever gets x, &x, &x.y, &x[i] or x.y[1:] can change x, or what is behind it if it is a pointer.
is_same_place_as :: proc(argument: ^ast.Expr, name: string) -> bool {
	if argument == nil || name == "" || root_name(argument) != name do return false
	#partial switch e in strip_parens(argument).derived_expr {
	case ^ast.Ident, ^ast.Slice_Expr, ^ast.Type_Cast, ^ast.Call_Expr: return true
	case ^ast.Unary_Expr: return e.op.kind == .And
	}
	return false
}

// using v and using E: the fields or the members get names of their own.
use_fields :: proc(used: ^ast.Expr, state: ^State) -> (ok: bool) {
	if enumeration := read_enum(plain_name(used)); enumeration != nil && lookup(state.env[:], plain_name(used)) == nil {
		for member in enumeration.members do append(&state.env, Binding{name = member, value = enum_value(enumeration, member) or_return})
		return true
	}
	whole := evaluate_pointer(used, state) or_return
	place, is_variable := place_of(used, state)
	if whole.kind == .Pointer {
		has_to_hold(state, not(is_nil(whole)), used.pos.line, fmt.tprintf("the pointer %s is nil", quoted(used)))
		whole = behind(whole)
	}
	if whole.kind != .Record do return unsupported(used.pos, "'using %s'", code_of(used))
	for field, i in whole.record.fields {
		value := get_field(whole, i)
		if is_variable {
			inside := inside_of(place, {field = i})
			inside.is_name = true
			value = named_place(inside, state)
		}
		append(&state.env, Binding{name = field.name, value = value})
	}
	return true
}

// Is there a change of something that isn't declared anywhere in here? Then it is a field, after a 'using'.
changes_unknown_names :: proc(lit: ^ast.Proc_Lit) -> bool {
	is_unknown :: proc(lit: ^ast.Proc_Lit, name: string) -> bool { return name != "" && name != "_" && count_declarations(lit, name) == 0 }
	for node in nodes_in(lit.body) do #partial switch n in node.derived {
	case ^ast.Assign_Stmt: for lhs in n.lhs do if is_unknown(lit, root_name(lhs)) do return true
	case ^ast.Unary_Expr:  if n.op.kind == .And && is_unknown(lit, root_name(n.expr)) do return true
	case ^ast.Slice_Expr:  if is_unknown(lit, root_name(n.expr)) do return true
	}
	return false
}
