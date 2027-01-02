package main

import "core:fmt"
import "core:slice"
import "core:strings"
import "z3"

Quantified :: struct {
	applied, elements, marks, indices: [dynamic]Term,
	real_pointers: [dynamic]Value,
	number_decl: ^z3.Func_Decl,
	definitions_of_preds, simple_cases: [dynamic]Term,
	facts_about_heaps: [dynamic]Facts_About_Heaps, // for any two heaps, see frames.odin
	replaced: [dynamic]^z3.Func_Decl,
	replacements, quantifiers_in_bodies: [dynamic]Term,
	recursive_functions: [dynamic]^z3.Func_Decl,
	recursive_bodies: [dynamic]Term,
	recursive_definitions: map[^z3.Func_Decl]struct { parameters: []Term, body: Term }, // as Z3 knows them
	has_sets: bool,
	flat_patterns: []Flat_Pattern,
	is_hypothesis, only_calculated, is_int_index: bool,
	too_large: map[Term]^Ast_Node, // what a forall says about an index that is no int
	loose_foralls, strict_foralls: [dynamic]Term,
	all_pairs: map[Term]Term, // see for_all_pairs()
	every_heap: []Term, // a lemma about nodes is about all of these columns too, see add_automatic_lemma()
	witnesses: []Value, // what has a name in the proof of a lemma
	has_good_pattern, has_all_patterns, has_open_patterns, has_sums, has_quantified: bool,
}

mentions :: proc(node: ^Ast_Node, name: string) -> bool {
	if node.type == .Ident && node.text == name do return true
	children := node.children[:]
	// In 'forall x in 0..<n :: a[x]' x is another one, but not in the range.
	if node.type == .Forall || node.type == .Exists || node.type == .Function do for var in variables_of(node) do if var.text == name do children = variables_of(node)
	for child in children do if mentions(child, name) do return true
	return false
}

// The variables go over the values of the Odin types, Int is the same as int. The body is the one of the node or a part of it.
evaluate_quantifier :: proc(node, body_node: ^Ast_Node, scope: ^Scope, smaller: ^Smaller = nil) -> (value: Value, ok: bool) {
	if is_too_late() do return
	is_exists := node.type == .Exists
	if is_exists && len(verifier.witnesses) > 0 && smaller == nil do return with_named_ones(node, body_node, scope)
	if keys := over_keys(node, scope); keys != node do return evaluate_quantifier(keys, last(keys), scope, smaller)
	if len(node.children) > 1 && smaller == nil do if low, high, expanded := is_expanded(first(node), body_node, scope); expanded {
		return expand_quantifier(node, body_node, scope, low, high)
	}
	if smaller == nil do if members := few_members(first(node)); len(members) > 0 {
		inner := new_clone(node^)
		inner.children = slice.clone_to_dynamic(node.children[1:])
		value = bool_value(true_formula if !is_exists else false_formula)
		for member in members {
			append(&scope.bound, Binding{name = first(node).text, value = member})
			defer pop(&scope.bound)
			one := evaluate_quantifier(inner, body_node, scope) or_return if len(inner.children) > 1 else evaluate_node(body_node, scope) or_return
			if one.kind != .Bool do return {}, clause_error(body_node, "this isn't a proposition")
			value.ast = or(value.ast, one.ast) if is_exists else and(value.ast, one.ast)
		}
		return value, true
	}
	// In 'forall o :: p(o) ==> (exists k in 0..<24 :: a[k] == o)' there is no term that says which k to look at, so all of them are there.
	if is_exists && smaller == nil && scope.pred == nil && len(scope.bound) > 0 && len(node.children) == 2 && first(node).type_name.name == IN_RANGE && !has_quantifier(body_node) {
		MOST_CHOICES :: 64
		if low, high, is_known := known_range(first(node), scope); is_known && high - low <= MOST_CHOICES do return expand_quantifier(node, body_node, scope, low, high)
	}
	if verifier.is_small && smaller == nil && first(node).type_name.name == IN_RANGE do return evaluate_in_small_world(node, body_node, scope)
	if body_node.id == (.Or if is_exists else .And) {
		left := evaluate_quantifier(node, body_node.children[0], scope, smaller) or_return
		right := evaluate_quantifier(node, last(body_node), scope, smaller) or_return
		return bool_value(or(left.ast, right.ast) if is_exists else and(left.ast, right.ast)), true
	}
	if !is_exists && body_node.id == .Implies && last(body_node).id == .And {
		condition, parts := body_node.children[0], body_node.children[1]
		left := evaluate_quantifier(node, join_nodes(.Implies, condition, parts.children[0]), scope, smaller) or_return
		right := evaluate_quantifier(node, join_nodes(.Implies, condition, parts.children[1]), scope, smaller) or_return
		return bool_value(and(left.ast, right.ast)), true
	}
	if !is_exists && body_node.type == .Forall {
		same_name := false
		for var in variables_of(node) do for other in variables_of(body_node) do same_name ||= other.text == var.text
		both := make_node(.Forall, node.line, node.text, ..variables_of(node))
		append(&both.children, ..body_node.children[:])
		if !same_name do return evaluate_quantifier(both, last(both), scope, smaller)
	}
	// forall k in l..<u :: forall p in l..<k :: ... is about two numbers too.
	if !is_exists && smaller == nil && body_node.id == .Implies && last(body_node).type == .Forall {
		condition, inner, is_free := first(body_node), last(body_node), true
		for var in variables_of(inner) {
			is_free &&= !mentions(condition, var.text)
			for other in variables_of(node) do is_free &&= other.text != var.text
		}
		if is_free {
			both := make_node(.Forall, node.line, node.text, ..variables_of(node))
			append(&both.children, ..variables_of(inner))
			says := last(inner)
			append(&both.children, join_nodes(.Implies, join_nodes(.And, condition, first(says)), last(says)) if says.id == .Implies else join_nodes(.Implies, condition, says))
			return evaluate_quantifier(both, last(both), scope)
		}
	}
	value = evaluate_forall(node, body_node, scope, smaller) or_return
	if verifier.is_int_index {
		// 'forall k in 0..<size(t) :: get(t, k) > 0', but get() takes an int. Z3 finds nothing to try for int!(k), so it is said for the k that are
		// one, and then for the others.
		value = evaluate_forall(node, body_node, scope, smaller, .Fits_In_Int) or_return
		others := evaluate_forall(node, body_node, scope, smaller, .Too_Large) or_return
		verifier.too_large[others.ast] = first(node)
		value.ast = and(value.ast, others.ast)
	}
	if smaller == nil && scope.pred == nil && len(scope.bound) == 0 && first(node).type_name.name == IN_RANGE && !has_quantifier(body_node) {
		MOST_WRITTEN_OUT :: 8
		if low, high, is_small := known_range(first(node), scope); is_small && high - low < MOST_WRITTEN_OUT {
			written_out := expand_quantifier(node, body_node, scope, low, high) or_return
			if !slice.contains(verifier.loose_foralls[:], value.ast) {
				append(&verifier.loose_foralls, value.ast)
				append(&verifier.strict_foralls, not(written_out.ast) if is_exists else written_out.ast)
			}
		}
	}
	if !is_exists {
		if smaller == nil do if says, is_there := for_all_pairs(node, body_node, scope); is_there do verifier.all_pairs[value.ast] = says
		if smaller == nil do if says, is_there := for_lowest(node, body_node, scope); is_there do value.ast = and(value.ast, says)
		return value, true
	}
	value.ast = not(value.ast)
	return value, true
}

/*
What is said about neighbours is true for any two of them, one step after the other:

	forall p in l..<u - 1 :: a[p] <= a[p + 1]		forall p, q :: l <= p && p < q && q <= u - 1 ==> a[p] <= a[q]

Z3 would need an induction for that. So wherever the left one is assumed the right one is known too, see with_all_pairs(). To prove the left one is enough.
*/
for_all_pairs :: proc(node, body_node: ^Ast_Node, scope: ^Scope) -> (says: Term, ok: bool) {
	if len(variables_of(node)) != 1 || len(scope.bound) > 0 || verifier.defining != nil do return
	var := first(node)
	has_range := var.type_name.name == IN_RANGE
	if !has_range && !is_exact_type(var.type_name) || has_range && (body_node.id != .Implies || len(conjuncts_of_node(first(body_node))) != 2) do return
	compared := last(body_node) if has_range else body_node
	#partial switch compared.id {
	case .Less, .Leq, .Gtr, .Geq, .Eq:
	case: return
	}
	name :: proc(line: int, text: string) -> ^Ast_Node { return make_node(.Ident, line, text) }
	with :: proc(node: ^Ast_Node, name: string, value: ^Ast_Node) -> ^Ast_Node { return with_value(node, name, value) }
	be_quiet()
	type := var.type_name
	if has_range {
		low, high := evaluate_node(first(var), scope) or_return, evaluate_node(last(var), scope) or_return
		type = {name = "Zahl" if low.unbounded || high.unbounded else "int"} // and then low - 1 is an int too, or there is nothing before low
	}
	one := make_node(.Int, var.line, "1")
	left, right := first(compared), last(compared)
	if !mentions(left, var.text) || !mentions(right, var.text) do return
	// Which side is the next one? And is it a[p + 1], or is the other one a[p - 1]?
	for is_turned in ([2]bool{false, true}) do for step in ([2]Node_Id{.Plus, .Minus}) {
		here, next := right if is_turned else left, left if is_turned else right
		moved := with(here, var.text, join_nodes(.Plus, name(var.line, var.text), one)) if step == .Plus else with(next, var.text, join_nodes(.Minus, name(var.line, var.text), one))
		if text_of_new_node(moved) != text_of_new_node(next if step == .Plus else here) do continue
		same := here if step == .Plus else next
		p, q := "#p", "#q"
		both := [2]^Ast_Node{with(same, var.text, name(var.line, p)), with(same, var.text, name(var.line, q))}
		if is_turned do both = {both[1], both[0]}
		limits := join_nodes(.Less, name(var.line, p), name(var.line, q))
		if has_range {
			low, high := first(var), last(var)
			if step == .Minus do low = join_nodes(.Minus, low, one)
			is_last_one := (.Inclusive in var.traversal_flags) == (step == .Minus) // is 'high' the last one that it is about?
			if .Inclusive in var.traversal_flags && step == .Plus do high, is_last_one = join_nodes(.Plus, high, one), true
			limits = join_nodes(.And, join_nodes(.Leq, low, name(var.line, p)), limits)
			limits = join_nodes(.And, limits, join_nodes(.Leq if is_last_one else .Less, name(var.line, q), high))
		}
		whole := make_node(.Forall, var.line, "forall", make_node(.Var, var.line, p), make_node(.Var, var.line, q), join_nodes(.Implies, limits, join_nodes(compared.id, both[0], both[1])))
		for other in variables_of(whole) do other.type_name = type
		value := evaluate_quantifier(whole, last(whole), scope) or_return
		return value.ast, true
	}
	return
}

// Only where it is assumed: 'not' and the left side of '==>' turn that around, and '==' is both of them.
with_all_pairs :: proc(formula: Term, is_assumed := true) -> Term {
	go :: proc(term: Term, is_assumed: bool) -> Term {
		if is_assumed do if more := verifier.all_pairs[term]; more != nil do return and(term, more)
		if !is_application(term) do return term
		kind := function_kind(function_of(term))
		if kind == z3.OP_EQ && sort_in(argument(term, 0)) == bool_sort {
			a, b := argument(term, 0), argument(term, 1)
			if go(a, true) == a && go(b, true) == b do return term
			return and(implies(go(a, !is_assumed), go(b, is_assumed)), implies(go(b, !is_assumed), go(a, is_assumed)))
		}
		if kind != z3.OP_AND && kind != z3.OP_OR && kind != z3.OP_NOT && kind != z3.OP_IMPLIES do return term
		parts := make([]Term, argument_count(term))
		is_same := true
		for &part, i in parts {
			part = go(argument(term, i), is_assumed != (kind == z3.OP_NOT || kind == z3.OP_IMPLIES && i == 0))
			is_same &&= part == argument(term, i)
		}
		return term if is_same else z3.mk_app(z3_context, function_of(term), u32(len(parts)), raw_data(parts))
	}
	return go(formula, is_assumed) if len(verifier.all_pairs) > 0 else formula
}

// 'forall n: Nat :: n >= first ==> f(n) < x' is about f(first) too, but nobody has asked for that. Two of them, from different numbers on, meet there.
for_lowest :: proc(node, body_node: ^Ast_Node, scope: ^Scope) -> (says: Term, ok: bool) {
	if body_node.id != .Implies do return
	depth := len(scope.bound)
	defer resize(&scope.bound, depth)
	fits := true_formula
	be_quiet()
	for var in variables_of(node) {
		low: ^Ast_Node
		for part in conjuncts_of_node(first(body_node)) do if len(part.children) == 2 do for name, i in part.children do if name.type == .Ident && name.text == var.text {
			other := part.children[1 - i]
			is_low := part.id == .Geq || part.id == .Gtr if i == 0 else part.id == .Leq || part.id == .Less
			for one in variables_of(node) do is_low &&= !mentions(other, one.text)
			if !is_low || low != nil do return
			low = other if part.id == .Geq || part.id == .Leq else join_nodes(.Plus, other, make_node(.Int, var.line, "1"))
		}
		if low == nil || var.type_name.name == IN_RANGE || var.type_name.name == "" do return
		type := named_type(var, var.type_name) or_return
		number := evaluate_node(low, scope) or_return
		if type.kind != .Int || number.kind != .Int do return
		fits = and(fits, fits_type(type, number.ast))
		append(&scope.bound, Binding{name = var.text, value = variable_value(type, number.ast)})
	}
	value := evaluate_node(body_node, scope) or_return
	return implies(fits, value.ast), value.kind == .Bool
}

// exists k :: p(k) is the same as p(n + 1) || exists k :: p(k)
with_named_ones :: proc(node, body_node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	MOST_WAYS :: 16
	named := verifier.witnesses
	verifier.witnesses = nil
	defer verifier.witnesses = named
	value = evaluate_quantifier(node, body_node, scope) or_return
	be_quiet()
	depth := len(scope.bound)
	defer resize(&scope.bound, depth)
	ways := 1
	for _ in variables_of(node) do ways *= len(named)
	search: for way in 0..<min(ways, MOST_WAYS) {
		way, fits := way, true_formula
		resize(&scope.bound, depth)
		for var in variables_of(node) {
			one := named[way % len(named)]
			way /= len(named)
			type, is_known := type_int, var.type_name.name == IN_RANGE
			if !is_known && var.type_name.name != "" do type, is_known = named_type(var, var.type_name)
			if !is_known || one.type == nil || type != one.type && (type.kind != .Int || one.kind != .Int) do continue search
			if type.kind == .Int do fits = and(fits, fits_type(type, one.ast))
			append(&scope.bound, Binding{name = var.text, value = one if type.kind != .Int else variable_value(type, one.ast)})
		}
		says := evaluate_node(body_node, scope) or_continue
		if says.kind == .Bool do value.ast = or(and(fits, says.ast), value.ast)
	}
	return value, true
}

few_members :: proc(variable: ^Ast_Node) -> (members: []Value) {
	MOST_MEMBERS :: 8
	name := variable.type_name
	if name.name == "" || name.name == IN_RANGE || !is_just_a_name(name) do return
	enumeration := read_enum(name.name)
	if enumeration == nil || len(enumeration.members) > MOST_MEMBERS do return
	members = make([]Value, len(enumeration.members))
	for &member, i in members do member, _ = enum_value(enumeration, enumeration.members[i])
	return
}

// For an exists it is about the opposite of the body, because it is the same as !(forall ... :: !body).
declare_number :: proc() {
	sort := int_sort
	verifier.number_decl = function("number!", {sort}, bool_sort)
	x := fresh_constant("x", sort)
	app := apply(verifier.number_decl, x)
	pattern := pattern(app)
	append(&verifier.marks, for_all({x}, {pattern}, app))
	for i in 0..=1 {
		number := int_const(i64(i))
		append(&verifier.marks, apply(verifier.number_decl, number))
	}
}

// What an exists says is there is often one of the variables.
with_witnesses :: proc(path, condition: Term, env: []Binding) -> Term {
	path := path
	if verifier.number_decl != nil && contains_quantifier(condition) do for binding in env do if binding.value.kind == .Int && (binding.ghost_type == nil || is_ghost_of(verifier.theorem, binding.name)) do path = and(path, apply(verifier.number_decl, binding.value.ast))
	return path
}

// The type that all calls with the variable want. If they want several of them, nobody knows which one is meant.
type_from_uses :: proc(var, body: ^Ast_Node, scope: ^Scope) -> (type: ^Type, ok: bool) {
	types: [dynamic]^Type
	add_types_from_use(&types, var.text, body, scope)
	for other in types do if other != types[0] {
		return nil, clause_error(var, "'%s' could be %s or %s here, so it needs its type: '%s: %s'", var.text, text_of_type(types[0]), text_of_type(other), var.text, text_of_type(types[0]))
	}
	return types[0] if len(types) > 0 else nil, true
}

add_types_from_use :: proc(types: ^[dynamic]^Type, name: string, node: ^Ast_Node, scope: ^Scope) {
	if is_call(node) {
		less := lookup(scope.env, node.text)
		for arg, i in node.children {
			if arg.type != .Ident || arg.text != name do continue
			if less != nil && less.value.type != nil && less.value.kind == .Procedure && i < less.value.length do add_once(types, less.value.params[i])
			// Several meanings are only one way to call it, and they are told apart by the types.
			for pred in node.meanings do if type := pred.types[i]; type.name != "" && (!type.is_polymorphic || type.name in verifier.type_names) {
				if one, is_known := named_type(pred.place, type); is_known do add_once(types, one)
				break
			}
		}
	}
	for child in node.children do add_types_from_use(types, name, child, scope)
}

has_length_of :: proc(node: ^Ast_Node, name: string) -> bool {
	for part in nodes_in(node) do if part.type == .Func && part.text == "len" && first(part).type == .Ident && first(part).text == name do return true
	return false
}

Index_Size :: enum { Any, Fits_In_Int, Too_Large }

evaluate_forall :: proc(node, body_node: ^Ast_Node, scope: ^Scope, smaller: ^Smaller, size := Index_Size.Any) -> (value: Value, ok: bool) {
	depth := len(scope.bound)
	defer resize(&scope.bound, depth)
	verifier.is_hypothesis = smaller != nil
	defer verifier.is_hypothesis = false
	variables: [dynamic]Term
	columns := verifier.every_heap // only for the outer one
	verifier.every_heap = nil
	limits := true_formula
	first_element := len(verifier.elements)
	defer {
		// Z3 can't match a[y * w + x], because it sorts the parts of a sum. But it can try values.
		for element in verifier.elements[first_element:] {
			count := 0
			for variable in variables do count += int(has_calculation(element, variable))
			verifier.has_sums ||= count > 1
		}
		resize(&verifier.elements, first_element)
	}
	for var in variables_of(node) {
		interval := ANYTHING
		if !mentions(body_node, var.text) && (smaller == nil || !mentions(smaller.decreases, var.text)) do continue
		type := type_int
		if var.type_name.name == IN_RANGE {
			low := evaluate_node(var.children[0], scope) or_return
			high := evaluate_node(last(var), scope) or_return
			for end in ([]^Value{&low, &high}) do if end.kind == .Sized do end^ = with_interval(int_value(to_zahl(end^).ast), limits_of(end.type))
			if low.kind != .Int || high.kind != .Int do return {}, clause_error(var, "the range of '%s' doesn't go from an int to an int", var.text)
			if low.unbounded || high.unbounded do type = type_zahl if size != .Fits_In_Int else type_int
			else do interval = {interval_of(low).low, interval_of(high).high - (0 if .Inclusive in var.traversal_flags else 1)}
		} else {
			if var.type_name.name == "" do type = type_from_uses(var, body_node, scope) or_return
			if var.type_name.name != "" || type == nil do type = named_type(var, var.type_name, allow_slice = smaller != nil || var.type_name.is_slice || var.type_name.is_procedure) or_return
			if smaller == nil && has_floats(type) && scope.may_use {
				if verifier.is_ieee do return {}, clause_error(var, "this can only be used for one number after the other, because '%s' could be a NaN", var.text)
			} else if smaller == nil && has_floats(type) {
				if .Real in body_node.traversal_flags do return {}, clause_error(var, "'%s' would be any number here, also one that isn't in %s. Write '%s: Real'", var.text, text_of_type(type), var.text)
				verifier.needs_ieee = true // it is about NaN too, and about nothing that isn't a float
			}
		}
		variable := fresh_constant(var.text, sort_of(type))
		limits = and(limits, fits_type(type, variable))
		if size == .Too_Large && type == type_zahl do limits = and(limits, not(fits_type(type_int, variable)))
		append(&variables, variable)
		value := variable_value(type, variable)
		if type.kind == .Int && type.range == .Nat do with_interval(value, limits_of(type))
		if type.kind == .Slice {
			param := lookup(scope.env, var.text) if smaller != nil else nil
			if param != nil do value.len = param.value.len
			if param == nil || has_length_of(smaller.decreases, var.text) {
				value.len = fresh_length("length")
				append(&variables, value.len)
			}
			limits = and(limits, is_valid(type, value))
		}
		if type == type_int && interval != ANYTHING do value = with_interval(value, interval)
		append(&scope.bound, Binding{name = var.text, value = value})
		if smaller != nil do limits = and(limits, type_invariant(variable_value(type, variable)))
	}
	measure: []Term
	if smaller != nil {
		measure = evaluate_measure(smaller.decreases, scope) or_return
		limits = and(limits, is_smaller(measure, smaller.than))
	}
	first, known := len(verifier.applied), scope.known
	scope.known = also_known(scope, limits)
	defer scope.known = known
	body := evaluate_node(body_node, scope) or_return
	if body.kind != .Bool do return {}, clause_error(node, "the body of '%s' isn't a proposition", node.text)
	verifier.is_int_index = false
	if smaller == nil && size == .Any && encodings.limits[type_int] != nil do for variable in scope.bound[depth:] {
		if variable.value.kind == .Int && variable.value.unbounded do verifier.is_int_index ||= contains(body.ast, apply(encodings.limits[type_int], variable.value.ast))
	}
	// Z3 only tries numbers for an exists that are somewhere in the formula. 0, 1 and the ones that another exists says are there are worth
	// a try too. So number!(x) is always true, and only a mark for them.
	numbers: [dynamic]Term
	if node.type == .Exists do for var in scope.bound[depth:] {
		if var.value.kind != .Int do break
		if verifier.number_decl == nil do declare_number()
		x := var.value.ast
		append(&numbers, apply(verifier.number_decl, x))
	}
	if len(numbers) < len(variables) do clear(&numbers)
	for number in numbers do body.ast = and(body.ast, number)
	if node.type == .Exists do body.ast = not(body.ast)
	for column in columns do if contains(body.ast, column) do append(&variables, column)
	if len(variables) == 0 do return bool_value(implies(limits, body.ast)), true
	patterns, strict := find_patterns(first, variables[:])
	if len(columns) > 0 && len(patterns) == 0 do return // the heap has to be one that is there
	if node.type == .Forall && smaller == nil && len(patterns) == 0 && len(strict) == 0 do for variable in variables do if sort_in(variable) == int_sort {
		moved := without_shift(verifier.elements[first_element:], variable)
		if moved == nil do continue
		body.ast, limits = simplified(replaced(body.ast, {variable}, {moved})), simplified(replaced(limits, {variable}, {moved}))
		for &element in verifier.elements[first_element:] do element = simplified(replaced(element, {variable}, {moved}))
	}
	if len(patterns) == 0 && smaller == nil do if other := without_unknown(variables[:], implies(limits, body.ast)); other != nil do return bool_value(other), true
	verifier.has_good_pattern = false
	for pattern in patterns do verifier.has_good_pattern ||= z3.get_pattern_num_terms(z3_context, pattern) == 1 && function_kind(function_of(z3.get_pattern(z3_context, pattern, 0))) != z3.OP_SELECT
	if len(patterns) == 0 && smaller != nil {
		first = len(verifier.applied)
		for a in measure do if argument_count(a) == 1 do append(&verifier.applied, a)
		patterns, strict = find_patterns(first, variables[:])
	}
	// With a[k + 1] in the body every a[k] makes the next one, and that has no end. The strict one needs all of what is read.
	if len(patterns) == 0 {
		MOST_READS :: 6
		reads: [dynamic]Term
		makes_more := false
		for element in verifier.elements[first_element:] do if !slice.contains(reads[:], element) {
			is_about_them := false
			for variable in variables {
				is_about_them ||= contains(element, variable)
				makes_more ||= has_calculation(element, variable)
			}
			if is_about_them do append(&reads, element)
		}
		has_all := makes_more && len(reads) <= MOST_READS
		for variable in variables {
			is_there := false
			for read in reads do is_there ||= contains(read, variable)
			has_all &&= is_there
		}
		if has_all do append(&strict, pattern(..reads[:]))
		// 'forall #same in i..<len(a) :: a[#same] == old(a[#same])' is there for what is read now. If a read of the old one makes one of the new one
		// then together with is_permutation(a, old(a)) that has no end.
		if variables_of(node)[0].text == "#same" && len(reads) > 0 do append(&patterns, pattern(reads[0]))
	}
	// Z3 hardly ever finds least(a, b[j:]), because there is a len(b) - j in it. So 'forall j :: row[j] == least(a, b[j:])' is there for row[j] too.
	if verifier.only_calculated && smaller == nil do for element in verifier.elements[first_element:] {
		has_all := is_operation(element, z3.OP_SELECT) && slice.contains(variables[:], argument(element, 1)) && allowed_in_pattern(element)
		for variable in variables do has_all &&= contains(element, variable)
		if has_all && len(patterns) > 0 do append(&patterns, pattern(element))
	}
	if len(numbers) > 0 {
		if len(patterns) == 0 {
			reads: [dynamic]Term
			for variable in variables do for element in verifier.elements[first_element:] do if argument(element, 1) == variable {
				append(&reads, element)
				break
			}
			if len(reads) == len(variables) do append(&patterns, pattern(..reads[:]))
		}
		append(&patterns, pattern(..numbers[:]))
	}
	// '(a[i] < 0) == has_factor(i, n)' is as much about every a[i].
	if len(variables) == 1 && len(patterns) > 0 && slice.any_of_proc(patterns[:], is_about_question) {
		for element in verifier.elements[first_element:] do if is_operation(element, z3.OP_SELECT) && argument(element, 1) == variables[0] && !contains(argument(element, 0), variables[0]) && allowed_in_pattern(element) {
			append(&patterns, pattern(element))
			break
		}
	}
	if node.type == .Forall && len(patterns) > 0 && is_factor(body.ast, variables[:]) do append(&patterns, pattern(apply(verifier.number_decl, variables[0])))
	type := scope.bound[len(scope.bound)-1].value.type
	// The weight makes Z3 prefer a term that it had before over one that came from using a forall, or that can keep it busy forever.
	weight: u32 = 1 if len(patterns) > 0 else 0
	is_loose := type.kind == .Array || type.kind == .Map
	for pattern in patterns do is_loose &&= function_kind(function_of(z3.get_pattern(z3_context, pattern, 0))) == z3.OP_SELECT
	if len(variables) > 1 || (type.kind != .Unknown || type.unknown.is_integer) && !is_loose {
		all := for_all(variables[:], patterns[:], implies(limits, body.ast), weight)
		for flat in verifier.flat_patterns do all = and(all, for_all(flat.variables, {flat.pattern}, replaced(implies(and(flat.equations, limits), body.ast), flat.known, flat.by), weight))
		strict_body := with_strict_patterns(implies(limits, body.ast))
		if len(strict) > 0 || strict_body != implies(limits, body.ast) {
			append(&verifier.loose_foralls, all)
			append(&verifier.strict_foralls, for_all(variables[:], strict[:] if len(strict) > 0 else patterns[:], strict_body, weight))
		}
		return bool_value(all), true
	}
	sort := sort_of(type)
	unknown := type.unknown
	if is_loose {
		if sort not_in verifier.marked_sorts do verifier.marked_sorts[sort] = new_clone(Unknown_Type{name = fmt.aprintf("array_%d", len(verifier.marked_sorts))})
		unknown = verifier.marked_sorts[sort]
	}
	if unknown.some == nil {
		unknown.some = fresh_constant("some", sort)
		unknown.is_marked = function(fmt.tprintf("is_marked_%s", unknown.name), {sort}, bool_sort)
		x := fresh_constant("x", sort)
		marked := apply(unknown.is_marked, x)
		pattern := pattern(marked)
		append(&verifier.marks, for_all({x}, {pattern}, marked))
	}
	marked := z3.mk_app(z3_context, unknown.is_marked, 1, &variables[0])
	if len(patterns) > 0 do append(&patterns, pattern(marked))
	result := z3.mk_forall_const(z3_context, weight, 1, &variables[0], u32(len(patterns)), raw_data(patterns), implies(and(marked, limits), body.ast))
	return bool_value(and(result, replaced(implies(limits, body.ast), {variables[0]}, {unknown.some}))), true
}

// 'forall j :: a[j + 1] == j' is about a[3] as well, but Z3 doesn't look for a j with j + 1 == 3. So it becomes 'a[j] == j - 1' if all indices are moved by the same number.
without_shift :: proc(elements: []Term, variable: Term) -> (moved: Term) {
	for element in elements do if contains(element, variable) {
		if !is_operation(element, z3.OP_SELECT) || contains(argument(element, 0), variable) do return nil
		shift := simplified(sub(argument(element, 1), variable))
		if !is_number(shift) || shift == int_const(0) do return nil
		without := sub(variable, shift)
		if moved != nil && moved != without do return nil
		moved = without
	}
	return
}

/*
Nothing says which v is worth a try if it is only there in an equation. So the other side of that takes its place:

	forall v :: (exists i, j :: j < i && a[i] == v && a[j] == v) ==> v == x		forall i, j :: j < i && a[j] == a[i] ==> a[i] == x
*/
without_unknown :: proc(variables: []Term, says: Term) -> Term {
	equal_to :: proc(variable: Term, conditions, variables: []Term) -> Term {
		for condition in conditions do if is_operation(condition, z3.OP_EQ) do for side in 0..=1 {
			value := argument(condition, 1 - side)
			is_free := argument(condition, side) == variable
			for other in variables do is_free &&= !contains(value, other)
			if is_free do return value
		}
		return nil
	}
	parts: [dynamic]Term
	flatten(says, true, &parts)
	search: for part, at in parts do if is_operation(part, z3.OP_NOT) && is_forall(argument(part, 0)) {
		inner := argument(part, 0)
		names, values := constants_for(inner), make([]Term, len(variables))
		conditions: [dynamic]Term
		flatten(body_for(inner, names), true, &conditions)
		for other, i in parts do if i != at do append(&conditions, other)
		for variable, i in variables {
			values[i] = equal_to(variable, conditions[:], variables)
			if values[i] == nil do continue search
		}
		patterns: [dynamic]^z3.Pattern
		for i in 0..<z3.get_quantifier_num_patterns(z3_context, inner) {
			terms := terms_of_pattern(inner, i, names)
			for &term in terms do term = replaced(term, variables, values)
			append(&patterns, pattern(..terms))
		}
		return for_all(names, patterns[:], replaced(not(all_of(conditions[:])), variables, values), 1)
	}
	return nil
}

is_about_question :: proc(pattern: ^z3.Pattern) -> bool { return z3.get_pattern_num_terms(z3_context, pattern) == 1 && verifier.questions[function_of(z3.get_pattern(z3_context, pattern, 0))] }

// With 'n * k == m ==> …' the k that an exists speaks about is worth a try: no pred may have it yet.
is_factor :: proc(body: Term, variables: []Term) -> bool {
	if len(variables) != 1 || sort_in(variables[0]) != int_sort do return false
	for equation in subterms(body) do if is_operation(equation, z3.OP_EQ) do for part in subterms(equation) do if factors := two_factors(part); slice.contains(factors, variables[0]) && !is_number(factors[0]) && !is_number(factors[1]) {
		if verifier.number_decl == nil do declare_number()
		return true
	}
	return false
}

// A forall is used for the values with which its preds already appear somewhere. Without a pred that is left to Z3.
For_Pattern :: struct {
	term: Term,
	variables: []bool,
}

// Z3 finds path(a, b, w - x) only where it says exactly the same. With path(a, b, y) and y == w - x it finds every path from a to b.
Flat_Pattern :: struct {
	variables: []Term,
	pattern: ^z3.Pattern,
	equations: Term,
	known, by: []Term, // n by y - 1, if the pred has n + 1
}

// path(a, b, n + 1) says everything about n, so path(a, b, y) is enough to know that n is y - 1.
solved_pattern :: proc(term: Term, variables: []Term) -> (flat: Flat_Pattern, ok: bool) {
	known, by, names: [dynamic]Term
	parts := slice.clone(arguments(term))
	for &part in parts do for variable in variables do if part != variable && is_arithmetic(part) && contains(part, variable) {
		if sort_in(variable) != int_sort do return
		shift := simplified(sub(part, variable))
		if !is_number(shift) || slice.contains(known[:], variable) do return
		name := fresh_constant("sum", int_sort)
		append(&names, name)
		append(&known, variable)
		append(&by, sub(name, shift))
		part = name
		break
	}
	pattern_term := apply(function_of(term), ..parts)
	for variable in variables {
		if contains(pattern_term, variable) == slice.contains(known[:], variable) do return
		if !slice.contains(known[:], variable) do append(&names, variable)
	}
	return {variables = names[:], pattern = pattern(pattern_term), equations = true_formula, known = known[:], by = by[:]}, len(known) > 0
}

find_flat_patterns :: proc(calculated, others: []For_Pattern, variables: []Term, is_hypothesis: bool) -> []Flat_Pattern {
	MOST :: 3
	is_recursive :: proc(term: Term, is_hypothesis: bool) -> bool {
		for pred in verifier.preds do if (pred.is_set || is_hypothesis && pred.recursive && pred.result_type != nil && pred.result_type.kind == .Bool) && (function_of(term) == pred.open_declaration || function_of(term) == pred.closed_declaration) do return true
		return false
	}
	// The length of a slice is there for every slice.
	is_own_number :: proc(term: Term, i: int) -> bool {
		for pred in verifier.preds do if function_of(term) == pred.open_declaration || function_of(term) == pred.closed_declaration {
			return sort_in(argument(term, i)) == int_sort && i < len(pred.params) && !strings.has_prefix(pred.params[i], "len(")
		}
		return false
	}
	found: [dynamic]Flat_Pattern
	for one in calculated do if is_recursive(one.term, is_hypothesis) && len(found) < MOST {
		if flat, is_solved := solved_pattern(one.term, variables); is_solved {
			append(&found, flat)
			continue
		}
		all := slice.clone_to_dynamic(variables)
		terms: [dynamic]Term
		equations := true_formula
		missing := slice.clone(variables)
		for candidate in slice.concatenate([][]For_Pattern{{one}, others, calculated}) {
			helps := false
			for variable in missing do helps ||= variable != nil && contains(candidate.term, variable)
			if !helps || len(terms) > 0 && candidate.term == one.term do continue
			parts := arguments(candidate.term)
			for &part, i in parts do if (is_arithmetic(part) || is_hypothesis && is_own_number(candidate.term, i)) && !slice.contains(variables, part) do for variable in variables do if !is_hypothesis && has_calculation(part, variable) || is_hypothesis && is_own_number(candidate.term, i) && contains(part, variable) {
				name := fresh_constant("sum", int_sort)
				append(&all, name)
				equations = and(equations, equal(name, part))
				part = name
				break
			}
			term := apply(function_of(candidate.term), ..parts)
			append(&terms, term)
			for &variable in missing do if variable != nil && contains(term, variable) do variable = nil
		}
		is_covered := true
		for variable in missing do is_covered &&= variable == nil
		if is_covered && equations != true_formula do append(&found, Flat_Pattern{variables = all[:], pattern = pattern(..terms[:]), equations = equations})
	}
	return found[:]
}

is_about_nodes :: proc(sort: ^z3.Sort) -> bool { return z3.get_sort_kind(z3_context, sort) == .DATATYPE_SORT }

find_patterns :: proc(first: int, variables: []Term) -> (patterns, strict: [dynamic]^z3.Pattern) {
	full, behind_fields, partial, calculated: [dynamic]For_Pattern
	kept: [dynamic]Term
	applied: [dynamic]Term
	napplied := len(verifier.applied) - first
	for term in verifier.applied[first:] {
		add_without_if(&applied, term)
		if open := revealed(term); open != term do add_without_if(&applied, open)
	}
	for term in applied {
		candidate := For_Pattern{replaced_functions(term, verifier.replaced[:], closed_applications()) if !verifier.has_open_patterns else term, make([]bool, len(variables))}
		found := 0
		for variable, i in variables do if contains(term, variable) {
			candidate.variables[i] = true
			found += 1
		}
		if found == 0 {
			append(&kept, term)
			continue
		}
		if !allowed_in_pattern(candidate.term) || slice.contains(variables, candidate.term) do continue
		calculates, is_behind_field := false, false
		for variable in variables {
			calculates ||= has_calculation(candidate.term, variable)
			is_behind_field ||= found == len(variables) && is_only_in_fields(candidate.term, variable)
		}
		if calculates do append(&calculated, candidate)
		else if found < len(variables) do append(&partial, candidate)
		else if is_behind_field do append(&behind_fields, candidate)
		else do append(&full, candidate)
	}
	resize(&verifier.applied, first)
	append(&verifier.applied, ..kept[:])
	others := slice.concatenate([][]For_Pattern{full[:], partial[:]})
	verifier.flat_patterns = nil
	if verifier.is_hypothesis do verifier.flat_patterns = find_flat_patterns(slice.concatenate([][]For_Pattern{calculated[:], others}), nil, variables, true)
	else if verifier.has_sets do verifier.flat_patterns = find_flat_patterns(calculated[:], others, variables, false)
	is_select :: proc(term: Term) -> bool { return function_kind(function_of(term)) == z3.OP_SELECT }
	// f(g(x)) and not g(x), because every use would add more of these. But f(x) is better than f(x)[i].
	add_full :: proc(full: []For_Pattern, patterns: ^[dynamic]^z3.Pattern) {
		outer: for &candidate in full {
			if is_too_late() do return
			for other in full {
				if other.term == candidate.term do continue
				if is_select(other.term) == is_select(candidate.term) && contains(other.term, candidate.term) && !verifier.has_all_patterns do continue outer
				if is_select(candidate.term) && !is_select(other.term) && contains(candidate.term, other.term) do continue outer
			}
			append(patterns, pattern(candidate.term))
		}
	}
	// In 'forall t :: is_in(t, list) == (size(t) == n)' every size(t) would bring size(t.left), and that one size(t.left.left).
	is_endless :: proc(term, variable: Term) -> bool {
		for part in arguments(term) do if !contains(part, variable) do return false
		return !is_operation(term, z3.OP_SELECT)
	}
	if len(variables) == 1 && is_about_nodes(sort_in(variables[0])) {
		has_end := false
		for candidate in full do has_end ||= !is_endless(candidate.term, variables[0])
		if has_end do for list in ([]^[dynamic]For_Pattern{&full, &behind_fields}) do for i := 0; i < len(list); {
			if is_endless(list[i].term, variables[0]) do ordered_remove(list, i)
			else do i += 1
		}
	}
	if len(behind_fields) > 0 do add_full(full[:], &strict)
	append(&full, ..behind_fields[:])
	add_full(full[:], &patterns)
	verifier.only_calculated = false
	if len(patterns) > 0 do return
	cover :: proc(partial: []For_Pattern, start, nvariables: int) -> (terms: [dynamic]Term) {
		missing := make([]bool, nvariables)
		for &m in missing do m = true
		for _, i in partial {
			candidate := partial[(start + i) % len(partial)]
			helps := false
			for has, j in candidate.variables do helps ||= has && missing[j]
			if !helps do continue
			append(&terms, candidate.term)
			for has, j in candidate.variables do if has do missing[j] = false
		}
		for m in missing do if m do clear(&terms)
		return
	}
	used: map[Term]bool
	for candidate, i in partial {
		if i > 0 && (len(applied) == napplied || used[candidate.term]) do continue
		terms := cover(partial[:], i, len(variables))
		if len(terms) == 0 do break
		for term in terms do used[term] = true
		append(&patterns, pattern(..terms[:]))
	}
	if len(patterns) > 0 || len(calculated) == 0 do return
	verifier.only_calculated = true
	clear(&full)
	for candidate in calculated {
		has_all := true
		for has in candidate.variables do has_all &&= has
		if has_all do append(&full, candidate)
	}
	add_full(full[:], &patterns)
	if len(patterns) > 0 do return
	append(&calculated, ..partial[:])
	if terms := cover(calculated[:], 0, len(variables)); len(terms) > 0 do append(&patterns, pattern(..terms[:]))
	return
}

has_calculation :: proc(term, variable: Term) -> bool {
	for part in subterms(term) do if is_application(part) && part != variable {
		kind := function_kind(function_of(part))
		if kind >= z3.OP_ANUM && kind < z3.OP_SELECT - 1 && contains(part, variable) do return true
	}
	return false
}

// f(x.memory) is there for every struct x with the same memory, also for the ones that using the forall makes, and that has no end. But
// sometimes the proof needs it. So if there is something like g(x) too then the strict version is only about that.
with_strict_patterns :: proc(formula: Term) -> Term {
	return replaced(formula, verifier.loose_foralls[:], verifier.strict_foralls[:])
}

is_only_in_fields :: proc(term, variable: Term) -> bool {
	is_getter :: proc(function: ^z3.Func_Decl) -> bool {
		for record in verifier.records_in_order do if slice.contains(record.getters, function) do return true
		return false
	}
	for part in subterms(term) do if is_application(part) && !is_getter(function_of(part)) {
		for part in arguments(part) do if part == variable do return false
	}
	return term != variable
}

add_without_if :: proc(terms: ^[dynamic]Term, term: Term, depth := 0) {
	found: Term
	if depth < 3 do for part in subterms(term) do if is_operation(part, z3.OP_ITE) {
		found = part
		break
	}
	if found == nil {
		append(terms, term)
		return
	}
	for i in 1..=2 {
		branch := argument(found, i)
		if is_after_overflow(branch) do continue
		add_without_if(terms, replaced(term, {found}, {branch}), depth + 1)
	}
}

is_after_overflow :: proc(term: Term) -> bool {
	if !is_application(term) do return false
	kind := function_kind(function_of(term))
	if kind != z3.OP_ADD && kind != z3.OP_SUB do return false
	number := argument(term, argument_count(term) - 1)
	return ast_kind(number) == .NUMERAL_AST && !is_inside(interval_of_number(number), limits_of(type_int))
}

closed_applications :: proc() -> []Term {
	apps := make([]Term, len(verifier.replacements))
	for i := 0; i < len(apps); i += 2 {
		apps[i] = apply(verifier.replaced[i+1], ..arguments(verifier.replacements[i]))
		apps[i+1] = apps[i]
	}
	return apps
}

contains :: proc(term, variable: Term) -> bool { return term == variable || slice.contains(subterms(term), variable) }

allowed_in_pattern :: proc(term: Term) -> bool {
	for part in subterms(term) do #partial switch ast_kind(part) {
	case .NUMERAL_AST:
	case .APP_AST:
		kind := function_kind(function_of(part))
		if kind >= z3.OP_EQ && kind <= z3.OP_OEQ do return false
		if part != term && argument_count(part) > 0 && sort_in(part) == bool_sort do return false
	case: return false
	}
	return true
}
