package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "z3"

/*
A map in the code is a struct that nobody sees, with two arrays: which keys are there, and what belongs to them. So a pointer to a map, old(m)
and a loop that changes a map are nothing new. m[k] is zero if k isn't there, as in Odin.

Two variables could be the same map, and then a change of one would change the other. So a map can't be copied, or be a part of something else.
*/

IS_THERE, BELONGS :: 0, 1

is_map :: proc(value: Value) -> bool { return value.type != nil && is_map_type(value.type) }
is_map_type :: proc(type: ^Type) -> bool { return type != nil && (type.kind == .Record || type.kind == .Pointer) && type.record != nil && type.record.is_map }

map_of :: proc(element: ^Type, key: ^Type = nil) -> ^Type {
	key := key if key != type_int else nil
	name := fmt.tprintf("map[%s]%s", text_of_type(key) if key != nil else "int", text_of_type(element))
	if record, is_known := verifier.records[name]; is_known do return type_of_record(record)
	record := new(Record)
	record.name = fmt.aprint(name)
	record.declared_name, record.is_map, record.complete = record.name, true, true
	record.fields = make([]Param, 2)
	record.fields[IS_THERE] = {"is_there", unique_type({kind = .Map, element = type_bool, key = key})}
	record.fields[BELONGS] = {"belongs", unique_type({kind = .Map, element = element, key = key})}
	verifier.records[record.name] = record
	append(&verifier.records_in_order, record)
	return type_of_record(record)
}

// Two keys have to be the same for Z3 if they are for Odin. An array for Z3 goes on behind its last element, NaN isn't itself, and two
// pointers can be different with the same behind them.
can_be_key :: proc(type: ^Type) -> bool { return !has_inside(type, {.Array, .Real, .Pointer, .Slice, .Map, .Union, .Unknown, .Procedure}) }

read_map_type :: proc(type: ^ast.Map_Type) -> ^Type {
	key := read_type(type.key, type.pos) or_else nil
	if key == nil || !can_be_key(key) do return nil
	element := read_element(type.value, type.pos) or_else nil
	return map_of(element, key) if element != nil && element.kind != .Unknown else nil
}

// In a package with maps in its code, or with a 'k in m' in a pred, map[int]T is one of them in the clauses too. Without them it is a slice that has
// no length.
has_maps_in_code :: proc() -> bool {
	if !verifier.looked_for_maps do for theorem in verifier.procs do if theorem.lit != nil do verifier.has_maps ||= len(find_all(theorem.lit, ^ast.Map_Type)) > 0
	asks_for_keys :: proc(pred: ^Pred, node: ^Ast_Node) -> bool {
		if node == nil do return false
		if at, is_param := slice.linear_search(pred.params[:], last(node).text if len(node.children) == 2 else ""); is_param && (node.id == .In || node.id == .Not_In) && at < len(pred.types) && pred.types[at].is_map do return true
		for child in node.children do if asks_for_keys(pred, child) do return true
		return false
	}
	if !verifier.looked_for_maps do for list in ([][dynamic]^Pred{verifier.preds, verifier.axioms, verifier.lemmas}) do for pred in list do if !pred.is_built_in do verifier.has_maps ||= asks_for_keys(pred, pred.body)
	verifier.looked_for_maps = true
	return verifier.has_maps
}

has_no_keys :: proc(whole: Value) -> Term {
	is_there := get_field(whole, IS_THERE)
	return equal(is_there.ast, zero(is_there.type).ast)
}

is_key :: proc(whole: Value, key: Term) -> Term { return element_at(get_field(whole, IS_THERE).ast, key) }

element_of_map :: proc(whole: Value, key: Term) -> Value {
	belongs := get_field(whole, BELONGS)
	element := as_int({type = belongs.type.element, ast = element_at(belongs.ast, key)})
	if element.kind == .Slice do return loaded({type = element.type, ast = if_then_else(is_key(whole, key), element.ast, stored(element.type, zero(element.type)))})
	return choose(bool_value(is_key(whole, key)), element, zero(element.type)) or_else element
}

with_key :: proc(whole: Value, key: Term, element: Value) -> Value {
	fields := fields_of(whole)
	fields[IS_THERE].ast = with_element(fields[IS_THERE].ast, key, true_formula)
	fields[BELONGS].ast = with_element(fields[BELONGS].ast, key, stored(fields[BELONGS].type.element, element))
	return make_struct(whole.type, fields)
}

without_key :: proc(whole: Value, key: Term) -> Value {
	fields := fields_of(whole)
	fields[IS_THERE].ast = with_element(fields[IS_THERE].ast, key, false_formula)
	return make_struct(whole.type, fields)
}

/*
len(m) is a function of the set of keys, and its rules are only there if somebody asks for it. The rules are only for sets that are finite, and
every map has one. For all sets of ints they would contradict each other: one can take away a key from an infinite one as often as one wants.
*/
Key_Functions :: struct { sort: ^z3.Sort, count, is_finite, some: ^z3.Func_Decl }

number_of_keys :: proc(whole: Value) -> Term {
	is_there := get_field(whole if whole.kind == .Record else behind(whole), IS_THERE)
	if n, is_known := count_known_keys(is_there.ast); is_known do return int_const(n)
	functions := functions_of_keys(is_there)
	note_finite(functions, is_there.ast)
	return apply(functions.count, is_there.ast)
}

// For a map that is written down, like {1 = a, 7 = b}. A loop over it is done round by round then, whatever the order is.
count_known_keys :: proc(keys: Term) -> (n: i64, is_known: bool) {
	MOST :: 16
	seen: [dynamic]Term
	rest := keys
	for ; is_operation(rest, z3.OP_STORE); rest = argument(rest, 0) {
		key, is_new := argument(rest, 1), true
		for other in seen {
			same := simplified(equal(key, other))
			if same != true_formula && same != false_formula do return
			is_new &&= same == false_formula
		}
		if !is_new do continue
		append(&seen, key)
		if argument(rest, 2) != true_formula && argument(rest, 2) != false_formula || len(seen) > MOST do return
		n += i64(argument(rest, 2) == true_formula)
	}
	return n, is_operation(rest, z3.OP_CONST_ARRAY) && argument(rest, 0) == false_formula
}

// What is put into a map or taken out doesn't have to be said again, see the rules.
note_finite :: proc(functions: ^Key_Functions, keys: Term) {
	before := keys
	for is_operation(before, z3.OP_STORE) do before = argument(before, 0)
	add_once(&verifier.facts_about_keys, apply(functions.is_finite, before))
}

functions_of_keys :: proc(is_there: Value) -> (functions: ^Key_Functions) {
	for &known in verifier.key_functions do if known.sort == sort_of(is_there.type) do functions = &known
	if functions == nil {
		name, sort := fmt.tprintf("keys%d", len(verifier.key_functions)), sort_of(is_there.type)
		append(&verifier.key_functions, Key_Functions {
			sort      = sort,
			count     = function(fmt.tprintf("%s!count", name), {sort}, int_sort),
			is_finite = function(fmt.tprintf("%s!is_finite", name), {sort}, bool_sort),
			some      = function(fmt.tprintf("%s!some", name), {sort}, sort_of(key_of(is_there.type))),
		})
		functions = &verifier.key_functions[len(verifier.key_functions)-1]
		s, k := fresh_constant("s", sort), fresh_constant("k", sort_of(key_of(is_there.type)))
		count := apply(functions.count, s)
		add_once(&verifier.facts_about_keys, for_all({s}, {pattern(count)}, implies(apply(functions.is_finite, s), and(is_length(count), and(
			equal(equal(count, int_const(0)), equal(s, zero(is_there.type).ast)), implies(less(int_const(0), count), element_at(s, apply(functions.some, s))))))))
		for is_added in ([2]bool{true, false}) {
			after := with_element(s, k, true_formula if is_added else false_formula)
			change := if_then_else(element_at(s, k), int_const(0), int_const(1)) if is_added else if_then_else(element_at(s, k), int_const(-1), int_const(0))
			add_once(&verifier.facts_about_keys, for_all({s, k}, {pattern(apply(functions.count, after)), pattern(apply(functions.is_finite, after))}, implies(apply(functions.is_finite, s), and(
				apply(functions.is_finite, after), equal(apply(functions.count, after), add(count, change))))))
		}
	}
	return functions
}

/*
sum(m) adds up what belongs to the keys of m. Its rules are like those of len(m). A part of a map has no larger sum than the whole, unless
there is something negative in the rest, and 'some' finds it.
*/
Map_Sum :: struct { type: ^Type, sum, some: ^z3.Func_Decl }

sum_of_map :: proc(whole: Value) -> (sum: Value, ok: bool) {
	whole := whole if whole.kind == .Record else behind(whole)
	is_there, belongs := get_field(whole, IS_THERE), get_field(whole, BELONGS)
	if !is_integer_type(belongs.type.element) do return
	functions := functions_of_keys(is_there)
	note_finite(functions, is_there.ast)
	return {type = type_int, ast = apply(function_of_sum(whole, functions).sum, is_there.ast, belongs.ast), unbounded = true}, true
}

function_of_sum :: proc(whole: Value, functions: ^Key_Functions) -> ^Map_Sum {
	for &known in verifier.map_sums do if known.type == whole.type do return &known
	is_there, belongs := get_field(whole, IS_THERE), get_field(whole, BELONGS)
	keys, values, key := sort_of(is_there.type), sort_of(belongs.type), sort_of(key_of(is_there.type))
	name := fmt.tprintf("sum%d", len(verifier.map_sums))
	append(&verifier.map_sums, Map_Sum{whole.type, function(name, {keys, values}, int_sort), function(fmt.tprintf("%s!some", name), {keys, keys, values}, key)})
	its := &verifier.map_sums[len(verifier.map_sums)-1]
	s, t, b, k, v := fresh_constant("s", keys), fresh_constant("t", keys), fresh_constant("b", values), fresh_constant("k", key), fresh_constant("v", sort_of(belongs.type.element))
	number :: proc(type: ^Type, ast: Term) -> Term { return to_zahl(as_int({type = type.element, ast = ast})).ast }
	of_s, of_t, old, none := apply(its.sum, s, b), apply(its.sum, t, b), number(belongs.type, element_at(b, k)), int_const(0)
	rule :: proc(functions: ^Key_Functions, variables: []Term, s, left: Term, patterns: []^z3.Pattern, fact: Term) {
		add_once(&verifier.facts_about_keys, for_all(variables, patterns, implies(apply(functions.is_finite, s), fact)))
	}
	rule(functions, {s, b}, s, of_s, {pattern(of_s)}, implies(equal(s, zero(is_there.type).ast), equal(of_s, none)))
	with, without, other := apply(its.sum, with_element(s, k, true_formula), b), apply(its.sum, with_element(s, k, false_formula), b), apply(its.sum, s, with_element(b, k, v))
	rule(functions, {s, b, k}, s, with, {pattern(with)}, equal(with, add(of_s, if_then_else(element_at(s, k), none, old))))
	rule(functions, {s, b, k}, s, without, {pattern(without)}, equal(without, sub(of_s, if_then_else(element_at(s, k), old, none))))
	rule(functions, {s, b, k, v}, s, other, {pattern(other)}, equal(other, add(of_s, if_then_else(element_at(s, k), sub(number(belongs.type, v), old), none))))
	some := apply(its.some, s, t, b)
	is_negative := less(number(belongs.type, element_at(b, some)), none)
	rule(functions, {s, t, b}, s, of_s, {pattern(of_s, of_t)}, implies(apply(functions.is_finite, t), or(at_most(of_s, of_t), if_then_else(element_at(s, some), not(element_at(t, some)), and(element_at(t, some), is_negative)))))
	return its
}

/*
In a loop over m, seen(m) is the part of it with the keys of the rounds before. So what is said about all of them is said about those first, and in
the end it is m. SEEN has these sets, one for each round.
*/
SEEN :: "#seen "

note_seen :: proc(state: ^State, name: string, is_there, keys: Value, places: Term) {
	sets := Value{type = unique_type({kind = .Map, element = is_there.type})}
	sets.ast = fresh_constant("seen", sort_of(sets.type))
	i, k := fresh_constant("i", int_sort), fresh_constant("k", sort_of(key_of(is_there.type)))
	set, functions := element_at(sets.ast, i), functions_of_keys(is_there)
	is_round := and(at_most(int_const(0), i), at_most(i, keys.len))
	assume(state, for_all({i}, {pattern(set)}, implies(is_round, and(and(apply(functions.is_finite, set), equal(apply(functions.count, set), i)),
		and(implies(equal(i, int_const(0)), equal(set, zero(is_there.type).ast)), implies(equal(i, keys.len), equal(set, is_there.ast)))))))
	assume(state, for_all({i, k}, {pattern(element_at(set, k))}, implies(is_round, equal(element_at(set, k), and(element_at(is_there.ast, k), less(element_at(places, k), i))))))
	append(&state.env, Binding{name = fmt.aprintf("%s%s", SEEN, name), value = sets})
}

seen_part :: proc(env: []Binding, name: string, whole: Value, more: i64 = 0) -> (part: Value, ok: bool) {
	#reverse for binding, at in env do if strings.has_prefix(binding.name, SEEN) && binding.name[len(SEEN):] == name {
		index := lookup_first(env[at:], "#index")
		if index == nil do return
		part = whole if whole.kind == .Record else behind(whole)
		round := add(index.value.ast, int_const(more)) if more != 0 else index.value.ast
		return with_change(part, {{field = IS_THERE}}, {type = get_field(part, IS_THERE).type, ast = element_at(binding.value.ast, round)}), true
	}
	return
}

// What this round adds. Nothing overflows while the code adds up, because the sum with one more key is a part of the whole sum too, and Z3 has to
// see that one before the code has it.
note_next_key :: proc(name: string, state: ^State) {
	whole, is_known := name_value(state.env[:], name)
	if !is_known || !is_map(whole) do return
	before, after := seen_part(state.env[:], name, whole) or_else {}, seen_part(state.env[:], name, whole, 1) or_else {}
	index, keys := lookup_position(state.env[:], "#index"), lookup_position(state.env[:], "#elements")
	key := element_at(state.env[keys].value.ast, state.env[index].value.ast)
	set := get_field(after, IS_THERE).ast
	assume(state, and(equal(set, with_element(get_field(before, IS_THERE).ast, key, true_formula)), element_at(set, key)))
	is_summed := false
	for known in verifier.map_sums do is_summed ||= known.type == after.type
	if !is_summed do return
	less, more := sum_of_map(before) or_else {}, sum_of_map(after) or_else {}
	assume(state, equal(more.ast, add(less.ast, to_zahl(element_of_map(after, key)).ast)))
}

lookup_first :: proc(env: []Binding, name: string) -> ^Binding {
	for &binding in env do if binding.name == name do return &binding
	return nil
}

// m becomes seen(m), or nothing if it isn't in there
with_seen :: proc(node: ^Ast_Node, name: string) -> ^Ast_Node {
	if !mentions(node, name) do return nil
	name := name
	return rewritten(node, &name, proc(name: ^string, node: ^Ast_Node) -> bool {
		if node.type == .Func && (node.text == "old" || node.text == "at") do return true
		if node.type != .Ident || node.id != .None || node.text != name^ do return false
		node^ = make_node(.Func, node.line, "seen", new_clone(node^))^
		return true
	})
}

// The map in m[k], also if m is a pointer to it, or nothing if this is something else.
map_in_code :: proc(expression: ^ast.Expr, state: ^State) -> (whole: Value, is_one: bool, ok: bool) {
	name := plain_name(expression)
	if behind, is_behind := strip_parens(expression).derived_expr.(^ast.Deref_Expr); is_behind do name = plain_name(behind.expr)
	if _, is_field := strip_parens(expression).derived_expr.(^ast.Selector_Expr); is_field {
		is_one = is_map(value_in_a_hurry(expression, state))
		if is_one do whole = evaluate(expression, state) or_return
		return whole, is_one, true
	}
	if known := lookup(state.env[:], name); name == "" || known == nil || !is_map(known.value) do return {}, false, true
	whole = lookup(state.env[:], name).value
	if is_gone(whole) do return {}, false, unsupported(expression.pos, ABOUT_GONE, name)
	if whole.kind != .Pointer do return whole, true, true
	has_to_hold(state, not(is_nil(whole)), expression.pos.line, fmt.tprintf("the pointer '%s' to a map is nil", name))
	return behind(whole), true, true
}

// Only to see what it is
value_in_a_hurry :: proc(expression: ^ast.Expr, state: ^State) -> Value {
	be_quiet()
	other := fork(state, true_formula)
	return evaluate(expression, &other) or_else {}
}

key_in_code :: proc(expression: ^ast.Expr, type: ^Type, state: ^State) -> (key: Term, ok: bool) {
	return as_key(evaluate(expression, state) or_return, type) or_return, true
}

as_key :: proc(value: Value, type: ^Type) -> (key: Term, ok: bool) {
	// A Zahl has an integer term, but its storage must preserve keys outside int.
	key_type := key_of(type.record.fields[IS_THERE].type)
	fitting := coerce(value, key_type) or_return
	return stored(key_type, fitting), true
}

make_map :: proc(lit: ^ast.Comp_Lit, type: ^Type, state: ^State) -> (whole: Value, ok: bool) {
	whole = zero(type)
	for elem in lit.elems {
		pair := elem.derived_expr.(^ast.Field_Value) or_else nil
		if pair == nil do return {}, unsupported(elem.pos, "an element of a map without a key")
		key := key_in_code(pair.field, type, state) or_return
		value := evaluate_as(pair.value, state, type.record.fields[BELONGS].type.element, false) or_return
		must_be_only_one(pair.value, value) or_return
		whole = with_key(whole, key, value)
	}
	return whole, true
}

has_map :: proc(type: ^Type, outer: ^Enclosing_Type = nil) -> bool {
	for parent := outer; parent != nil; parent = parent.outer do if parent.type == type do return false
	here := Enclosing_Type{type, outer}
	if is_map_type(type) do return type.kind == .Record
	if type.kind == .Record || type.kind == .Union do for field in type.record.fields do if has_map(field.type, &here) do return true
	return type.element != nil && type.kind != .Procedure && type.kind != .Pointer && has_map(type.element, &here)
}

/*
A MAP HAS ONE OWNER

For Odin a map is a pointer to what is in it, and here it is a value. That is the same as long as nobody else has it, because a second one would see
every change. So a map, or something with a map in it, only gets into a variable, a field or an element if it is a new one: a literal or the result
of a call. And what a call gives is new, because nobody can return anything but a new one or a variable of its own.

A copy is fine as long as nobody changes any map. Then it is only there to look at, and can't be returned.
*/
must_be_only_one :: proc(source: ^ast.Expr, value: Value, returned_from: ^State = nil) -> (ok: bool) {
	if value.type == nil || value.kind == .Pointer || !has_map(value.type) || is_new_map(source, returned_from) do return true
	if returned_from != nil do return unsupported(source.pos, "returning %s, which has a map that somebody else has too, and only a new one or one of its own variables", quoted(source))
	return unsupported(source.pos, "a copy of a map (a change of one would be a change of the other too)")
}

is_new_map :: proc(source: ^ast.Expr, returned_from: ^State) -> bool {
	#partial switch e in without_exit(source).derived_expr {
	case ^ast.Call_Expr, ^ast.Comp_Lit: return true
	case ^ast.Ternary_If_Expr: return is_new_map(e.x, returned_from) && is_new_map(e.y, returned_from)
	case ^ast.Ident:
		if e.name == "nil" do return true
		if returned_from == nil do return false
		at := lookup_position(returned_from.env[:], e.name)
		if at < len(verifier.theorem.params) do return false
		_, is_part := returned_from.env[at].value.special.(^Place)
		return !is_part && !returned_from.env[at].is_copy
	}
	if returned_from == nil do return false
	// A union can have a map in it, and get a number.
	be_quiet()
	own := State{path = returned_from.path, env = returned_from.env}
	value, ok := evaluate(source, &own)
	return ok && value.type != nil && !has_map(value.type)
}

changes_a_map :: proc(changes: Changes, env: []Binding) -> bool {
	for binding in env do if type := binding.value.type; type != nil && (changes.names[binding.name] || changes.elements[binding.name] || changes.through[binding.name]) {
		if has_map(type_of_record(type.record) if type.kind == .Pointer else type) do return true
	}
	return false
}

// Nobody changes 'name' or any map in the whole procedure. What is declared later has its own ones.
is_only_looked_at :: proc(name: string, env: []Binding) -> bool {
	changes: Changes
	find_changes(&changes, verifier.theorem.lit.body)
	return !changes.names[name] && !changes.elements[name] && !changes_a_map(changes, env)
}

print_map :: proc(model: ^z3.Model, whole: Value, depth: int) {
	SHOWN :: 6
	keys: [dynamic]Term
	rest := value_in(model, get_field(whole, IS_THERE).ast)
	for ; is_operation(rest, z3.OP_STORE); rest = argument(rest, 0) do add_once(&keys, argument(rest, 1))
	log("map{{")
	shown := 0
	for key in keys do if value_in(model, is_key(whole, key)) == true_formula && shown < SHOWN {
		log(", " if shown > 0 else "")
		if type := key_of(get_field(whole, IS_THERE).type); type.kind == .Int do log("%s", number_in(model, key))
		else do print_value(model, {type = type, ast = key}, depth + 1)
		log(" = ")
		print_value(model, element_of_map(whole, key), depth + 1)
		shown += 1
	}
	if is_operation(rest, z3.OP_CONST_ARRAY) && argument(rest, 0) == true_formula do log(", and every other key" if shown > 0 else "every key")
	log("}}")
}

delete_key_of :: proc(call: ^ast.Call_Expr, state: ^State) -> (ok: bool) {
	if len(call.args) != 2 do return unsupported(call.pos, "this delete_key")
	place, is_place := pointed_at(call.args[0], state)
	if !is_place || !is_map(value_of_target(state.env[place.variable].value, place.path)) do return unsupported(call.pos, "delete_key with anything but a pointer to a local map")
	whole := value_of_target(state.env[place.variable].value, place.path)
	key := key_in_code(call.args[1], whole.type, state) or_return
	change_place(state, place, without_key(whole, key), call.pos.line, in_place(inside_of(place, {is_key = true, index = key})))
	return true
}

// 'forall n in m :: ...' is about all keys of a map. The parser made 'forall #n in 0..<len(m) :: ... m[#n] ...' out of it, because it can't know
// that this isn't a slice.
over_keys :: proc(node: ^Ast_Node, scope: ^Scope) -> ^Ast_Node {
	Keys :: struct {
		index, key: string,
		whole: ^Ast_Node,
		type: string,
	}
	node := node
	for var, i in variables_of(node) do if var.type_name.name == IN_RANGE && len(var.text) > 1 && var.text[0] == '#' && last(var).text == "len" && len(last(var).children) == 1 {
		whole := first(last(var))
		position := position_in_log()
		value, ok := evaluate_node(whole, scope)
		if !ok do take_messages(position)
		if !ok || !is_map(value) do continue
		keys := Keys{var.text, var.text[1:], whole, text_of_type(key_of(get_field(value, IS_THERE).type))}
		node = rewritten(node, &keys, proc(keys: ^Keys, node: ^Ast_Node) -> bool {
			is_index :: proc(keys: ^Keys, node: ^Ast_Node) -> bool { return node.type == .Ident && node.id == .None && node.text == keys.index }
			switch {
			case node.type == .Var && node.text == keys.index:
				node^ = make_node(.Var, node.line, keys.key)^
				node.type_name.name = keys.type
				return true
			case (node.id == .Leq || node.id == .Less) && is_index(keys, first(node)) || node.id == .Leq && is_index(keys, last(node)):
				node^ = join_nodes(.In, make_node(.Ident, node.line, keys.key), copy_node(keys.whole))^
				return true
			case node.type == .Index && len(node.children) == 2 && is_index(keys, last(node)):
				node^ = make_node(.Ident, node.line, keys.key)^
				return true
			}
			return false
		})
	}
	return node
}
