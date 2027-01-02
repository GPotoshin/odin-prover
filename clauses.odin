package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"

Scope :: struct {
	theorem: ^Theorem,
	env, old: []Binding,
	result: ^Value, // copied into the proof allocator, as nested scopes may retain it
	bound: [dynamic]Binding,
	labels: []Label,
	later: []Binding, // in old() and at(): the variables of now, which weren't all there yet
	pred: ^Pred,
	body: ^Ast_Node, // of the pred, or the part of it that is its value, and
	body_type: ^Type, // the type that it should have
	may_use: bool,
	closed: bool, // recursive preds aren't replaced by their bodies, see define_once()
	outer: ^Scope,
	steps: Term,
	known: Term, // the conditions around it: 's != ""' in 's != "" ==> ...', or nil
}

// p in the clauses of a procedure that changes what is behind it, see is_variable_of_caller()
variable_of_caller :: proc(scope: ^Scope, name: string) -> (value: Value, is_one: bool) {
	known := lookup(scope.env, name)
	if known == nil || !known.is_of_caller || lookup(scope.bound[:], name) != nil do return
	return known.value, true
}

// Until the end of the block nothing is printed, and nothing has to be proved.
@(deferred_out = end_quiet)
be_quiet :: proc() -> (was_quiet: bool) {
	was_quiet, verifier.is_quiet = verifier.is_quiet, true
	return
}

end_quiet :: proc(was_quiet: bool) { verifier.is_quiet = was_quiet }
clause_error :: proc(node: ^Ast_Node, format: string, args: ..any) -> (ok: bool) {
	if verifier.said_why != nil && verifier.said_why.line == node.line do return false // what comes after the reason is only noise
	return not_verified(node.line, format, ..args)
}

names_bound :: proc(env: []Binding) -> []string {
	names := make([]string, len(env))
	for &name, i in names do name = env[i].name
	return names
}

similar_field :: proc(value: Value, name: string) -> string {
	if value.type == nil || value.type.record == nil do return ""
	names := make([]string, len(value.record.fields))
	for &field, i in names do field = value.record.fields[i].name
	return did_you_mean(name, names)
}

// What a message calls the type of a value
kind_of :: proc(value: Value) -> string {
	if value.type == nil || value.kind == .Nil || value.kind == .Literal || value.kind == .Member do return fmt.tprintf("%v", value.kind)
	if value.unbounded do return "Zahl"
	return "all the results together" if value.type.record != nil && strings.has_prefix(value.type.record.name, "results of ") else text_of_type(value.type)
}

or_error :: proc(value: Value, ok: bool, node: ^Ast_Node, format: string, args: ..any) -> (Value, bool) {
	if !ok do clause_error(node, format, ..args)
	return value, ok
}

evaluate_clause :: proc(clause: Clause, scope: ^Scope, is_claimed := false) -> (condition: Term, ok: bool) {
	verifier.clause_has_facts, verifier.said_why = false, nil
	around := verifier.in_clause // the invariant of a type is another clause inside of this one
	defer verifier.in_clause = around
	verifier.in_clause = {claims = true_formula, claims_here = true_formula, is_claimed = is_claimed, is_required = clause.type == .Requires}
	if clause.type == .Use && len(verifier.groups) > 0 do choose_lemma(clause, scope)
	if clause.type == .Use && !use_axiom(clause) {
		if verifier.defining == nil && !verifier.is_quiet do detail("in '%s'", clause.text)
		return
	}
	keep_type_names()
	verifier.type_names = copy_of(scope.theorem.type_names)
	value: Value
	scope.may_use = clause.type == .Use
	scope.closed = clause.type == .Use && clause.prop.type == .Forall
	defer scope.closed = false
	value, ok = evaluate_node(clause.prop, scope)
	if ok && value.kind != .Bool do ok = clause_error(clause.prop, "the clause isn't a proposition")
	if !ok && verifier.defining == nil && !verifier.is_quiet do detail("in '%s'", clause.text)
	return and(value.ast, verifier.claims) if ok else nil, ok
}

use_axiom :: proc(clause: Clause) -> (ok: bool) {
	node := clause.prop
	for node.type == .Forall || node.id == .Implies do node = last(node)
	if is_call(node) {
		for axiom in verifier.axioms do if axiom.name == node.text {
			add_once(&verifier.theorem.relies_on, axiom)
			return true
		}
		for lemma in verifier.lemma_theorems do if lemma.key == node.text {
			if !slice.contains(members_with(verifier.theorem), lemma) {
				if !may_use_lemma(verifier.theorem, lemma) do break
				add_once(&verifier.theorem.calls, lemma)
				if clause.prop.type == .Forall do verifier.theorem.for_all[lemma] = true
			}
			return true
		}
	}
	for group in verifier.groups do if is_call(node) && group.name == node.text do return clause_error(clause.prop, "there is no lemma in '%s' for these types", name_in_file(group.name))
	return clause_error(clause.prop, "only an axiom, or a lemma from above, can be used here, like in 'use forall x: int :: name(x)'")
}

// If one number in a calculation or a comparison is exact then nothing in it overflows: 'quo * y + rem == (1 << 64) * hi + lo'
is_exact :: proc(value: Value) -> bool { return value.kind == .Int && value.unbounded }

can_overflow :: proc(node: ^Ast_Node) -> bool {
	#partial switch node.id {
	case .Plus, .Minus, .Times, .Neg: return true
	}
	return node.type == .If && (can_overflow(node.children[1]) || can_overflow(node.children[2]))
}

evaluate_exactly :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	switch {
	case !can_overflow(node): value = evaluate_node(node, scope) or_return
	case node.type == .If:
		condition := evaluate_node(first(node), scope) or_return
		then, otherwise := branches_of(scope, condition)
		a := evaluate_exactly(node.children[1], &then) or_return
		b := evaluate_exactly(node.children[2], &otherwise) or_return
		if condition.kind != .Bool || !is_exact(a) || !is_exact(b) do return evaluate_node(node, scope)
		return {type = a.type, ast = if_then_else(condition.ast, a.ast, b.ast), unbounded = true}, true
	case len(node.children) == 1:
		value, ok = unary(operators[node.id].token, evaluate_exactly(first(node), scope) or_return)
		if !ok do return evaluate_node(node, scope)
	case:
		left := evaluate_exactly(first(node), scope) or_return
		right := evaluate_exactly(node.children[1], scope) or_return
		left, right = operands_of(node, left, right) or_return
		if is_mixed(left, right) do return evaluate_node(node, scope)
		value, ok = binary(operators[node.id].token, left, right)
		if !ok do return evaluate_node(node, scope)
	}
	return to_zahl(value) if value.kind == .Sized || value.kind == .Int else value, true
}

// What is given for 'n: Zahl' is calculated exactly too: fits(x, 2 * n)
evaluate_argument :: proc(arg: ^Ast_Node, i: int, users: []^Pred, scope: ^Scope) -> (value: Value, ok: bool) {
	wants_type := true
	for user in users do wants_type &&= user.types[i].is_constant && user.types[i].name == "typeid"
	if wants_type {
		if arg.type != .Ident && arg.type != .Field do return {}, clause_error(arg, "'%s' isn't the name of a type", text_of_node(arg))
		return {type = type_typeid, ast = true_formula, special = named_type(arg, {name = text_of_node(arg)}) or_return}, true
	}
	wants_exact := can_overflow(arg)
	for user in users do wants_exact &&= is_exact_type(user.types[i])
	if wants_exact do return evaluate_exactly(arg, scope)
	value = evaluate_node(arg, scope) or_return
	// p in a procedure that changes what is behind it is that variable here. As an argument it has the type that the code says: ^T, and p^ is the T.
	if arg.type == .Ident && has_fields(value.type) && lookup(scope.bound[:], arg.text) == nil do if _, is_one := variable_of_caller(scope, arg.text); is_one && !is_package_variable(arg.text) do value = pointer_to(value) or_return
	if verifier.is_guarded && .Real in arg.traversal_flags && !is_float_value(value) do claim_finite(arg, value, scope) or_return
	return value, true
}

branches_of :: proc(scope: ^Scope, condition: Value) -> (then, otherwise: Scope) {
	then, otherwise = scope^, scope^
	if condition.kind == .Bool do then.known, otherwise.known = also_known(scope, condition.ast), also_known(scope, not(condition.ast))
	return
}

// All parts of an if or a switch that is the whole body get the type of the result: Leaf{...} and Binary{...} are both a Tree.
evaluate_part :: proc(part, whole: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	if scope.body != whole || scope.body_type == nil do return evaluate_node(part, scope)
	scope.body = part
	defer scope.body = whole
	value = evaluate_node(part, scope) or_return
	converted, fits := coerce(value, scope.body_type)
	return converted if fits else value, true
}

also_known :: proc(scope: ^Scope, condition: Term) -> Term { return and(scope.known, condition) if scope.known != nil else condition }

is_float_value :: proc(value: Value) -> bool { return value.type != nil && is_float(value.type) }
is_rounded :: proc(value: Value) -> bool { return value.type != nil && is_float(part_of_complex(value.type)) }
is_exact_real :: proc(value: Value) -> bool { return value.type != nil && part_of_complex(value.type) == type_real }

exactly :: proc(node: ^Ast_Node, value: Value) -> (exact: Value, ok: bool) {
	if !is_rounded(value) do return value, true
	if is_complex(value.type) do return or_error(to_complex(value, complex_type(EXACT_COMPLEX)), node, ABOUT_REALS)
	return or_error(to_real(value, type_real), node, ABOUT_REALS)
}

// In a #Real nothing is rounded. Without it there is no answer to whether x + y is, if one of them is a float and the other one a Real.
operands_of :: proc(node: ^Ast_Node, left, right: Value) -> (x, y: Value, ok: bool) {
	if .Real in node.traversal_flags do return exactly(node, left) or_return, exactly(node, right) or_return, true
	if !(is_rounded(left) && is_exact_real(right) || is_rounded(right) && is_exact_real(left)) do return left, right, true
	return left, right, clause_error(node, "'%s' is %s and '%s' is %s. In '%s(%s)' both are exact", text_of_node(first(node)), kind_of(left), text_of_node(last(node)), kind_of(right), REAL_MARK, text_of_node(node))
}

evaluate_node :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	is_whole := .As_Real in node.traversal_flags
	if verifier.is_guarded || verifier.is_ieee do value = evaluate_with_claims(node, scope, is_whole) or_return
	else do value = evaluate_as_written(node, scope) or_return
	if len(verifier.roundings) > 0 do keep_clause_roundings(scope, node.line)
	if is_whole do return exactly(node, value)
	return value, true
}

// 1/2 is 0 in Odin. If a real number is needed later then somebody meant a half, see to_real().
note_lost_rest :: proc(node: ^Ast_Node, left, right: Value, value: ^Value) {
	if value.kind != .Int || !value.is_untyped do return
	for side in ([2]Value{left, right}) do if quotient, is_one := side.special.(^Ast_Node); is_one do value.special = quotient
	if node.id != .Divide do return
	up, up_known := known_integer(left.ast)
	down, down_known := known_integer(right.ast)
	if up_known && down_known && down != 0 && up %% down != 0 do value.special = node
}

evaluate_as_written :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	if precedence(node.id) == SINGLE {
		operand := evaluate_node(first(node), scope) or_return
		value = or_error(unary(operators[node.id].token, operand), node, "'%s' doesn't work on this type", node.text) or_return
		note_lost_rest(node, operand, operand, &value)
		return value, true
	}
	if node.id == .And && verifier.expanding > 0 {
		first, second := first(node), last(node)
		if has_bits(first) && !has_bits(second) do first, second = second, first
		a := evaluate_node(first, scope) or_return
		if a.kind == .Bool && a.ast == false_formula do return a, true
		b := evaluate_node(second, scope) or_return
		if a.kind == .Bool && b.kind == .Bool do return bool_value(and(a.ast, b.ast)), true
	}
	if node.id == .Eq || node.id == .Neq do for side, i in node.children do if node.children[1-i].type == .Ident && node.children[1-i].text == "nil" && side.type == .Ident {
		// What changes behind a pointer is a variable of the caller. So only its binding knows if the pointer is nil.
		if _, is_one := variable_of_caller(scope, side.text); !is_one do continue
		is_nil := lookup(scope.env, side.text).is_nil
		if is_nil == nil do continue
		return bool_value(is_nil if node.id == .Eq else not(is_nil)), true
	}
	if node.id != .None {
		if comparison, is_one := compare_length(node, scope); is_one do return comparison, true
		calculations := len(verifier.calculations)
		left := evaluate_node(first(node), scope) or_return
		calculations_left := len(verifier.calculations)
		if verifier.expanding > 0 && node.id == .Implies && left.kind == .Bool && left.ast == false_formula do return bool_value(true_formula), true
		inner := scope^
		if left.kind == .Bool do #partial switch node.id {
		case .Or: inner.known = also_known(scope, not(left.ast))
		case .And, .Implies: inner.known = also_known(scope, left.ast)
		}
		right: Value
		if is_exact(left) && can_overflow(last(node)) do right = evaluate_exactly(last(node), &inner) or_return
		else {
			right = evaluate_node(last(node), &inner) or_return
			if is_exact(right) && can_overflow(first(node)) {
				remove_range(&verifier.calculations, calculations, calculations_left)
				left = evaluate_exactly(first(node), scope) or_return
			}
		}
		if node.id == .Implies && left.kind == .Bool do left.ast = not(left.ast)
		if len(scope.bound) == 0 && scope.pred == nil do verifier.calculating = {clause = node, line = node.line}
		is_number :: proc(value: Value) -> bool { return value.type != nil && is_integer_type(value.type) }
		left, right = with_its_length(left, first(node), scope), with_its_length(right, last(node), scope)
		if verifier.is_ieee && .Real in node.traversal_flags && (is_rounded(left) || is_rounded(right)) {
			if is_complex(left.type) || is_complex(right.type) do return {}, clause_error(node, ABOUT_REALS)
			return or_error(ieee_exactly(operators[node.id].token, left, right), node, ABOUT_REALS)
		}
		left, right = operands_of(node, left, right) or_return
		is_shift := node.id == .Shift_Left || node.id == .Shift_Right // the result of 'x << n' has the type of x
		if .Real not_in node.traversal_flags && (is_no_integer(left, right) || is_no_integer(right, left)) do return {}, clause_error(node, "'%s' is %s and '%s' is %s, and Odin doesn't make an integer of a fraction", text_of_node(first(node)), kind_of(left), text_of_node(last(node)), kind_of(right))
		if !is_shift && is_mixed(left, right) do return {}, mixed_error(node, first(node), last(node), left, right)
		if value, ok = binary(operators[node.id].token, left, right); !ok && is_number(left) && is_number(right) do value, ok = binary(operators[node.id].token, left if is_shift else to_zahl(left), to_zahl(right))
		for sides, i in ([2][2]Value{{left, right}, {right, left}}) do if !ok && sides[1].kind == .Nil && (node.id == .Eq || node.id == .Neq) {
			side := text_of_node(first(node) if i == 0 else last(node))
			if sides[0].kind == .Slice do return {}, clause_error(node, "a clause can't ask if a slice is nil, but 'len(%s) == 0' works", side)
		}
		if !ok do return {}, clause_error(node, "'%s' doesn't work here, '%s' is %s and '%s' is %s", node.text, text_of_node(first(node)), kind_of(left), text_of_node(last(node)), kind_of(right))
		note_lost_rest(node, left, right, &value)
		return value, true
	}
	switch node.type {
	case .Literal: return evaluate_literal(node, scope)
	case .Rest: return {}, clause_error(node, "'..' only works in {a, ..x}")
	case .Convert:
		operand := evaluate_node(first(node), scope) or_return
		type := named_type(node, node.type_name) or_return
		return or_error(transmuted(operand, type), node, "this can't be transmuted, only from and to unsigned integers and bit sets with as many bits")
	case .Member: return {type = type_member, special = node.text}, true
	case .Update:
		value = evaluate_node(first(node), scope) or_return
		index := evaluate_node(node.children[1], scope) or_return
		elem := evaluate_node(last(node), scope) or_return
		if is_list(value.type) && index.kind == .Int { // {..x[:i], e, ..x[i + 1:]}
			rest := part_of_list(node, value, {add(index.ast, int_const(1)), nil}, scope) or_return
			changed := or_error(list_of_values(value.type, {elem}, rest), node, "'%s' has no such elements", text_of_node(first(node))) or_return
			return use_built_in("list_joined", node, {part_of_list(node, value, {nil, index.ast}, scope) or_return, changed}, scope)
		}
		if is_map(value) && value.kind == .Record {
			key, is_key := as_key(index, value.type)
			belongs, fits := coerce(elem, value.record.fields[BELONGS].type.element)
			return with_key(value, key, belongs), is_key && fits || clause_error(node, "'%s' has no such keys or values", text_of_node(first(node)))
		}
		matches := (value.kind == .Map || value.kind == .Array || value.kind == .Slice) && index.kind == .Int
		if matches do elem, matches = coerce(elem, value.type.element)
		if !matches do return {}, clause_error(node, "[... := ...] doesn't work on these types")
		value.ast = with_element(value.ast, index.ast, stored(value.type.element, elem))
		return value, true
	case .None, .Rel, .Var, .Set, .List, .Case: return {}, clause_error(node, "'%s' isn't supported in a proof yet", node.text)
	case .Int:    return or_error(int_literal(node.text), node, "'%s' doesn't fit in an int", node.text)
	case .Float:
		if strings.has_suffix(node.text, "i") do return or_error(complex_literal(node.text), node, "'%s' isn't a number that can be used here", node.text)
		return or_error(float_literal(node.text), node, "'%s' isn't a number that can be used here", node.text)
	case .Rune:   return or_error(rune_literal(node.text), node, "%s isn't a character", node.text)
	case .String: return or_error(string_literal(node.text), node, "%s isn't a string", node.text)
	case .Struct: return evaluate_struct(node, scope)
	case .Switch: return evaluate_switch(node, scope)
	case .Forall, .Exists: return evaluate_quantifier(node, last(node), scope)
	case .Function: return evaluate_function(node, scope)
	case .Address: return or_error(pointer_to(evaluate_node(first(node), scope) or_return), node, "'&' only works on a struct or a union")
	case .Behind:
		if variable, is_one := variable_of_caller(scope, text_of_node(first(node))); is_one do return variable, true
		pointer := evaluate_node(first(node), scope) or_return
		if pointer.kind != .Pointer || heap_pointer(pointer.type) do return {}, clause_error(node, "'^' only works on a pointer")
		return behind(pointer), true
	case .Variant:
		whole := evaluate_node(first(node), scope) or_return
		type := named_type(node, node.type_name) or_return
		if whole.kind != .Union || variant_of(whole.type, type) < 0 do return {}, clause_error(node, "this isn't a union with such a type in it")
		return get_field(whole, variant_of(whole.type, type)), true
	case .Index:
		if span, found := heap_span_in_clause(first(node), scope); found {
			index := evaluate_node(last(node), scope) or_return
			if index.kind == .Sized do index = to_zahl(index)
			if index.kind != .Int do return {}, clause_error(node, "expected an integer index")
			return {type = span.element, ast = element_at(span.ast, heap_slot(span, index.ast))}, true
		}
		slice := evaluate_node(first(node), scope) or_return
		index := evaluate_node(last(node), scope) or_return
		if index.kind == .Sized && !is_map(slice) do index = to_zahl(index)
		if is_list(slice.type) || slice.kind == .Literal do return element_of_list(node, slice, index, scope)
		if is_map(slice) do if key, fits := as_key(index, slice.type); fits {
			value = element_of_map(slice if slice.kind == .Record else behind(slice), key)
			append(&verifier.applied, is_key(slice, key))
			return value, true
		}
		if slice.kind == .Array && slice.type.enumeration != nil do if position, is_key := position_in(slice.type, index); is_key do index = int_value(position)
		is_bound := false
		for variable in scope.bound do is_bound ||= variable.value.ast == index.ast || contains(index.ast, variable.value.ast)
		if slice.kind == .String {
			if byte, is_known := known_byte_at(slice, index.ast); is_known && !is_bound do return byte, true
			byte, reads := byte_of(slice, index.ast, learned_from(scope.known))
			for read in reads do if len(scope.bound) > 0 && read != nil && allowed_in_pattern(read) do append(&verifier.elements, read)
			return byte, true
		}
		if (slice.kind != .Slice && slice.kind != .Map && slice.kind != .Array) || index.kind != .Int do return {}, clause_error(node, "the index doesn't work on these types")
		if slice.type.element.kind == .Slice do return element_of(slice, index.ast), true
		value = {type = slice.type.element, ast = element_in_table(slice.ast, index.ast) if !is_bound else element_at(slice.ast, index.ast)}
		if slice.kind == .Map || slice.kind == .Array || slice.is_loose {
			append(&verifier.applied, value.ast)
			value = as_int(value)
		} else if len(scope.bound) > 0 && allowed_in_pattern(value.ast) do append(&verifier.elements, value.ast)
		return value, true
	case .Part:
		slice := with_its_length(evaluate_node(first(node), scope) or_return, first(node), scope)
		is_text := slice.kind == .String
		if is_text do slice = bytes_of(slice, learned_from(scope.known))
		if slice.kind != .Slice && slice.kind != .Map && !is_list(slice.type) do return {}, clause_error(node, "only slices and strings have parts")
		ends: [2]Term
		for &end, i in ends do if child := node.children[i + 1]; child.type != .None {
			number := evaluate_node(child, scope) or_return
			if number.kind != .Int do return {}, clause_error(child, "this isn't a number")
			end = number.ast
		}
		if is_list(slice.type) do return part_of_list(node, slice, ends, scope)
		value = part_of_slice(slice, ends[0], ends[1], scope.known if is_text else nil)
		if is_text do return text_from(value), true
		if value.ast != slice.ast do append(&verifier.applied, value.ast)
		return value, true
	case .Field:
		if first(node).type == .Ident && lookup(scope.bound[:], first(node).text) == nil && lookup(scope.env, first(node).text) == nil {
			if enumeration := read_enum(first(node).text); enumeration != nil do return or_error(enum_value(enumeration, node.text), node, "there is no '%s' in the enum", node.text)
		}
		value = evaluate_node(first(node), scope) or_return
		if part, found := array_component(value, node.text); found {
			append(&verifier.applied, part.ast)
			return as_int(part), true
		}
		position := -1
		if value.kind == .Pointer && is_holder(value.record) && has_fields(value.record.fields[0].type) do value = behind(value)
		if value.kind == .Record || value.kind == .Pointer || value.kind == .Row {
			if owner := promoted_by(value.record, node.text); owner >= 0 do value = get_field(value, owner)
			position = find_field(value.record, node.text)
		}
		if heap_pointer(value.type) {
			if t := heap_member(value, node.text); t != nil && t.kind != .Slice {
				if field, available := heap_read(scope.env, value, node.text); available {
					append(&verifier.applied, field.ast)
					return field, true
				}
			}
			return {}, clause_error(node, "a heap field needs a current heap, and a slice needs an index or len")
		}
		if position < 0 do return {}, clause_error(node, "there is no field '%s' here%s", node.text, similar_field(value, node.text))
		return get_field(value, position), true
	case .If:
		condition := evaluate_node(first(node), scope) or_return
		then, otherwise := branches_of(scope, condition)
		x := evaluate_part(node.children[1], node, &then) or_return
		y := evaluate_part(last(node), node, &otherwise) or_return
		return or_error(choose(condition, x, y), node, "'%s' doesn't work on these types", node.text)
	case .Let:
		depth := len(scope.bound)
		append(&scope.bound, Binding{name = node.text, value = evaluate_node(first(node), scope) or_return})
		value, ok = evaluate_part(last(node), node, scope)
		resize(&scope.bound, depth)
		return
	case .Ident:
		if binding := lookup(scope.bound[:], node.text); binding != nil do return binding.value, true
		if scope.result != nil && lookup(scope.env, node.text) == nil do for result, i in scope.theorem.results do if result.name == node.text do return get_field(scope.result^, i), true
		result_name := name_of_result(scope.theorem)
		is_result := scope.theorem.has_result && node.text == result_name && lookup(scope.env, node.text) == nil
		is_result ||= scope.theorem.result.name != "" && node.text == scope.theorem.result.name
		if is_result && scope.result != nil do return scope.result^, true
		value, ok = name_value(scope.env, node.text)
		if _, is_one := variable_of_caller(scope, node.text); is_one && !has_fields(value.type) && value.kind != .Array && !is_package_variable(node.text) do return {}, clause_error(node, "'%s' is a pointer here, and what is behind it is '%s^'", node.text, node.text)
		if ok do return
		if n, is_number := number_of_type(verifier.type_names[node.text]); is_number do return untyped(int_const(i64(n))), true // $N
		if value = constant(identifier_expression(node.text)); value.ast != nil do return value, true
		if len(node.meanings) > 0 do return pred_as_value(node, scope)
		if theorem := find_any_procedure(node.text); theorem != nil {
			why: string
			if value, why, ok = procedure_value(theorem); ok do return
			return {}, clause_error(node, "'%s' can't be a value, because %s", name_in_file(node.text), why if why != "" else "of its parameters")
		}
		if lookup(scope.later, node.text) != nil do clause_error(node, "'%s' didn't exist yet at that point. If it is only an index, it belongs outside: 'old(a)[%s]'", node.text, node.text)
		else if is_result do clause_error(node, "the result can't be used")
		else if scope.result != nil && len(scope.theorem.results) > 0 {
			names := make([]string, len(scope.theorem.results))
			for result, i in scope.theorem.results do names[i] = result.name
			clause_error(node, "'%s' isn't known here. The results are %s", node.text, strings.join(names, ", "))
		} else if node.text in verifier.variables && scope.pred != nil {
			if scope.outer != nil && !scope.pred.recursive do return evaluate_node(node, scope.outer) // whoever uses the pred has it
			clause_error(node, "'%s' is a variable of the package, and a pred that calls itself only knows its parameters. Give it one for that", name_in_file(node.text))
		}
		else do clause_error(node, "'%s' isn't known here%s", node.text, did_you_mean(node.text, names_bound(scope.bound[:]), names_bound(scope.env), {result_name}))
		return
	case .Func:
		if len(verifier.heap_columns) > 0 && node.text == "heap_false_count" && len(node.children) == 1 && first(node).type == .Field {
			field := first(node)
			owner := evaluate_node(first(field), scope) or_return
			if heap_member(owner, field.text) == type_bool {
				if count := find_ghost(scope.env, false_count_name(heap_column(owner.record, field.text))); count != nil do return count.value, true
			}
			return {}, clause_error(node, "heap_false_count needs a boolean heap field")
		}
		if node.text == "string" && len(node.children) == 1 {
			bytes := text_in(evaluate_node(first(node), scope) or_return)
			if bytes.kind == .String || bytes.kind == .Slice && bytes.type.element == type_of_sized(8) do return bytes if bytes.kind == .String else text_from(bytes), true
		}
		if node.text == "len" && len(node.children) == 1 {
			if arg := first(node); arg.type == .Ident && lookup(scope.bound[:], arg.text) == nil && lookup(scope.env, arg.text) == nil && arg.text != name_of_result(scope.theorem) {
				if n, fixed := global_array_length(arg.text); fixed do return int_value(int_const(n)), true
			}
			if span, found := heap_span_in_clause(first(node), scope); found do return length_value(span.len), true
			slice := evaluate_node(first(node), scope) or_return
			if slice.kind == .Literal do return int_value(int_const(i64(len(slice.special.([]Value))))), true
			if is_list(slice.type) do return use_built_in("list_length", node, {slice}, scope)
			if length := length_of(slice, learned_from(scope.known)); length != nil do return length_value(length), true
			if known := lookup(scope.env, length_name(first(node).text)); known != nil do return known.value, true
			if slice.kind == .Map do return {}, clause_error(node, "nothing is known about the length of '%s' here, but it can be another parameter", first(node).text)
			return {}, clause_error(node, "'len' doesn't work on this type")
		}
		if node.text == "seen" && len(node.children) == 1 && len(node.meanings) == 0 {
			whole := evaluate_node(first(node), scope) or_return
			name := text_of_node(first(node).children[0] if first(node).type == .Behind else first(node))
			if part, is_seen := seen_part(scope.env, name, whole); is_map(whole) && is_seen do return part, true
			return {}, clause_error(node, "'seen(%s)' is what a loop over the map '%s' has seen in the rounds before, and there is no such loop around this", name, name)
		}
		if node.text == "sum" && len(node.children) == 1 && has_maps_in_code() && len(node.meanings) > 0 && node.meanings[0].is_built_in {
			position := position_in_log()
			if whole, is_known := evaluate_node(first(node), scope); !is_known do take_messages(position)
			else if is_map(whole) do return or_error(sum_of_map(whole), node, "'sum' only works on a map of integers")
		}
		if node.text == "size_of" && len(node.children) == 1 && len(node.meanings) == 0 {
			size := static_size(identifier_expression(first(node).text)) if first(node).type == .Ident && lookup(scope.bound[:], first(node).text) == nil && lookup(scope.env, first(node).text) == nil else 0
			if size == 0 do return {}, clause_error(node, "the size of '%s' isn't known here", text_of_node(first(node)))
			return untyped(int_const(size)), true
		}
		if node.text == "old" && len(node.children) == 1 {
			if scope.pred != nil do return {}, clause_error(node, "'old' can't be used in a pred, but its parameters can be old")
			old := scope^
			old.env, old.later, old.result = scope.old, scope.env, nil
			return evaluate_node(first(node), &old)
		}
		if node.text == "at" && len(node.children) == 2 {
			#reverse for label in scope.labels do if label.name == last(node).text {
				there := scope^
				there.env, there.later, there.result = label.env, scope.env, nil
				return evaluate_node(first(node), &there)
			}
			return {}, clause_error(last(node), "there is no label '%s' before this: 'at(x, label)' is built in, so a pred of your own called 'at' is never used", last(node).text)
		}
		if node.text == "Zahl" && len(node.children) == 1 {
			value = evaluate_node(first(node), scope) or_return
			if value.type == nil || !is_integer_type(value.type) do return {}, clause_error(node, "'Zahl' only works on a number")
			return to_zahl(value), true
		}
		if node.text == "int" && len(node.children) == 1 {
			value = evaluate_node(first(node), scope) or_return
			if value.type != nil && is_integer_type(value.type) do return fitted(type_int, to_zahl(value).ast, interval_of(to_zahl(value))), true
			#partial switch value.kind {
			case .Bool: return with_interval(int_value(if_then_else(value.ast, int_const(1), int_const(0))), {0, 1}), true
			case .Enum: return number_of_member(value), true
			}
			return {}, clause_error(node, "'int' only works on a number, a bool and an enum")
		}
		if node.text == "Real" && len(node.children) == 1 {
			x := evaluate_node(first(node), scope) or_return
			return or_error(to_real(x, type_real), node, "'Real' only works on a number")
		}
		if node.text == EXACT_COMPLEX && len(node.children) == 1 do if type := number_in_clause(node.text); type != nil {
			return or_error(to_complex(evaluate_node(first(node), scope) or_return, type), node, "'%s' only works on a number", node.text)
		}
		if ieee_predicate(node.text) && len(node.meanings) == 0 && find_declaration(node.text) == nil {
			if len(node.children) != 1 do return {}, clause_error(node, "'%s' needs one float", node.text)
			x := evaluate_node(first(node), scope) or_return
			if !is_float_value(x) do return {}, clause_error(node, "'%s' needs a float", node.text)
			return ieee_test(node.text, x) if ieee_float(x.type) else test_of_number(node.text, x), true
		}
		if node.text == CALLED {
			called := evaluate_node(first(node), scope) or_return
			if called.kind != .Procedure do return {}, clause_error(node, "'%s' isn't a procedure", text_of_node(first(node)))
			return evaluate_value_use(node, node.children[1:], called, scope)
		}
		if len(node.children) == 1 && first(node).type == .Ident do if limit, is_limit := limit_of_type(node.text, first(node).text); is_limit do return limit, true
		for env in ([2][]Binding{scope.bound[:], scope.env}) do if binding := lookup(env, node.text); binding != nil && binding.value.type != nil && binding.value.kind == .Procedure {
			return evaluate_value_use(node, node.children[:], binding.value, scope)
		}
		// Only the call with the same parameters is the returned value, max(b, a) is another call.
		is_result := scope.theorem.has_result && node.text == scope.theorem.key && len(node.children) == len(scope.theorem.params) && scope.outer == nil
		if is_result do for arg, i in node.children do is_result &&= arg.type == .Ident && arg.text == scope.theorem.params[i].name && lookup(scope.bound[:], arg.text) == nil
		if !is_result {
			// A pred is asked before a procedure of the same name, so 'f(x)' in a clause of a caller means the logic
			// function and not what the procedure promises. That is a silent loss: in test/toccata/defunctionalization
			// the caller's true ensures came out wrong, and the other way round the same ambiguity can prove anything
			// the pred happens to say. Neither is worth guessing, so say what is wrong and let a name change fix it.
			if len(node.meanings) > 0 && procedure_in_clause(node.text) != nil {
				return {}, clause_error(node, "'%s' is both a pred and a procedure, so this could mean either; give one of them another name", node.text)
			}
			if len(node.meanings) > 0 do return evaluate_overloaded(node, scope)
			if scope.may_use do for axiom in verifier.axioms do if axiom.name == node.text do return evaluate_used(node, axiom, scope)
			if scope.may_use do for lemma in verifier.lemmas do if lemma.name == node.text do return evaluate_used(node, lemma, scope)
			if used := procedure_in_clause(node.text); used != nil do return evaluate_procedure_use(node, used, scope)
			if len(procedures_named(node.text)) > 0 {
				arguments := make([]Value, len(node.children))
				for arg, i in node.children do arguments[i] = evaluate_node(arg, scope) or_return
				if member := find_in_group(node.text, arguments); member != nil do return evaluate_procedure_use(node, member, scope)
				return {}, clause_error(node, "there is a '%s', but not for these types", node.text)
			}
			built_in, known, built_in_ok := evaluate_built_in(node, scope)
			if known do return built_in, built_in_ok
			arguments: [dynamic]Value
			if len(node.children) == 1 do if target := declared_integer(node.text); target != nil {
				number := evaluate_node(first(node), scope) or_return
				return or_error(convert_number(number, target), node, "invalid conversion to '%s'", node.text)
			}
			if is_built_in_call(node.text) {
				for arg in node.children {
					argument := evaluate_node(arg, scope) or_return
					if node.text == "abs" && .Real in node.traversal_flags && is_complex(argument.type) do argument = exactly(arg, argument) or_return // the one of Odin rounds
					append(&arguments, argument)
				}
				if len(scope.bound) == 0 && scope.pred == nil do verifier.calculating = {clause = node, line = node.line}
				built_in, known, built_in_ok = built_in_call(node.text, arguments[:])
				verifier.calculating = {}
				if known && built_in_ok do return built_in, true
			}
			if function, is_exact := exact_function_named(node.text); is_exact && len(node.children) == 1 {
				value, _, ok = exact_function(node.text, {evaluate_node(first(node), scope) or_return})
				return or_error(value, ok, node, "'%s' only works on a number", node.text)
			}
			if type := type_named(node.text) if len(node.children) == 1 && find_declaration(node.text) != nil else nil; is_union(type) {
				return or_error(coerce(evaluate_node(first(node), scope) or_return, type), node, "this isn't one of the types in '%s'", node.text)
			}
			if name := new_name_of(node.text); name != "" do return {}, clause_error(node, "'%s' is called '%s' now", node.text, name)
			names: [dynamic]string
			for list in ([3][]^Pred{verifier.preds[:], verifier.lemmas[:], verifier.axioms[:]}) do for pred in list {
				if pred.name == node.text do return {}, clause_error(node, "'%s' has '%s', and %d can't be given to that", node.text, strings.join(pred.params[:len(pred.params) - len(pred.lengths) - len(pred.columns)], ", "), len(node.children))
				append(&names, pred.name)
			}
			if node.text == VISITS do return {}, clause_error(node, "visits() needs a recursive pred over nodes and a node, like visits(list(x), n)")
			return {}, clause_error(node, "'%s' isn't known here%s", node.text, did_you_mean(node.text, names[:]))
		}
		if scope.result != nil do return scope.result^, true
		return {}, clause_error(node, "the result can't be used")
	}
	return
}

// What an axiom or a lemma says about these parameters. That is only known for the ones that fit its types, and if it uses itself, only for
// something smaller.
evaluate_used :: proc(node: ^Ast_Node, used: ^Pred, scope: ^Scope) -> (value: Value, ok: bool) {
	if len(node.children) != len(used.params) do return {}, clause_error(node, "'%s' needs %d parameters", node.text, len(used.params))
	limits := true_formula
	params: [dynamic]Binding
	args: [dynamic]Value
	for arg, i in node.children do append(&args, evaluate_argument(arg, i, {used}, scope) or_return)
	for arg in args do if verifier.is_ieee && has_floats(arg.type) {
		if verifier.has_all_patterns do return // the prover can come up with a NaN that isn't in the program
		if used.is_polymorphic do known_for_numbers(arg.type)
	}
	keep_type_names()
	if used.is_polymorphic do verifier.type_names = match_types(used, args[:])
	if len(used.conditions) > 0 && !(holds_where(used) or_else false) do return {}, clause_error(node, "'%s' isn't for these types: %s", used.name, used.where_text)
	for arg, i in args {
		param := arg
		if used.types[i].name != "" {
			type := named_type(used.place, used.types[i], allow_slice = true) or_return
			converted, matches := coerce(param, type)
			if !matches do return {}, wrong_type(node, i, used, param)
			param = converted
			limits = and(limits, is_valid(type, param))
			// It was proved for its own types, and x + x > x is right for a Zahl and wrong for an int.
			if type.kind == .Int do param = variable_value(type, param.ast)
		}
		append(&params, Binding{name = used.params[i], value = param})
	}
	inner := Scope{theorem = scope.theorem, env = with_ghosts(params[:], heap_in(scope.env)), closed = scope.closed, outer = scope, known = scope.known}
	for member in members_with(verifier.theorem) do if used == member.lemma {
		ways := ways_to_get_smaller(member)
		if len(ways) == 0 do return {}, clause_error(node, "'%s' uses itself, but it has no number, list or tree that could get smaller", used.name)
		limits = and(limits, is_smaller(evaluate_measure(ways[0], &inner) or_return, verifier.measure))
	}
	value = evaluate_node(used.body, &inner) or_return
	if value.kind != .Bool do return {}, clause_error(node, "'%s' isn't a proposition", used.name)
	value.ast = implies(limits, value.ast)
	return value, true
}

evaluate_switch :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	if first(node).id == .In do return evaluate_type_switch(node, scope)
	subject := evaluate_node(first(node), scope) or_return
	Part :: struct {
		node: ^Ast_Node,
		condition, value: Value,
	}
	parts: [dynamic]Part
	covered: map[string]bool
	for part in node.children[1:] {
		if len(parts) > 0 && parts[len(parts)-1].condition.ast == nil do return {}, clause_error(part, "after the case for all others there can't be another one")
		condition: Value
		for label in variables_of(part) {
			matches, comparable := binary(.Cmp_Eq, subject, as_case(evaluate_node(label, scope) or_return, subject.type))
			if !comparable do return {}, clause_error(label, "this case has another type than the value of the switch")
			condition = matches if condition.ast == nil else bool_value(or(condition.ast, matches.ast))
			if label.type == .Member || label.type == .Field do covered[label.text] = true
		}
		append(&parts, Part{part, condition, evaluate_part(last(part), node, scope) or_return})
	}
	if len(parts) == 0 do return {}, clause_error(node, "a switch needs a case")
	last := parts[len(parts)-1]
	if last.condition.ast != nil {
		if subject.kind != .Enum do return {}, clause_error(node, "this switch needs a 'case:' for all others")
		for member in subject.enumeration.members do if !covered[member] do return {}, clause_error(node, "in this switch the case '.%s' is missing", member)
	}
	value = last.value
	#reverse for part in parts[:len(parts)-1] {
		value, ok = choose(part.condition, part.value, value)
		if !ok do return {}, clause_error(part.node, "the case has another type than the ones after it")
	}
	return value, true
}

// T{x, y} | T{a = x, b = y} | value{a = x}, which is the value with another a
evaluate_struct :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	base, sets := first(node), node.children[1:]
	is_type := (base.type == .Ident || is_call(base) && len(base.meanings) == 0) && lookup(scope.bound[:], base.text) == nil && lookup(scope.env, base.text) == nil
	if is_type {
		name := Type_Name{name = base.text, arguments = make([]Type_Name, len(base.children))}
		for &argument, i in name.arguments do argument.name = base.children[i].text
		value_of_type := find_declaration(base.text)
		if value_of_type != nil do if _, is_array := value_of_type.derived_expr.(^ast.Array_Type); is_array {
			elements := make([]Value, len(sets))
			for set, i in sets do elements[i] = evaluate_node(first(set), scope) or_return
			return or_error(coerce({type = type_literal, special = elements}, named_type(base, name) or_return), node, "these aren't the elements of a '%s'", base.text)
		}
		if value_of_type != nil do if type, is_struct := value_of_type.derived_expr.(^ast.Struct_Type); is_struct {
			if type.poly_params != nil && len(base.children) == 0 do return {}, clause_error(node, "'%s' needs its types, as in %s(T){...}", base.text, base.text)
			value = zero(named_type(base, name) or_return)
		} else if _, is_bit_field := value_of_type.derived_expr.(^ast.Bit_Field_Type); is_bit_field do value = zero(named_type(base, name) or_return)
		if value.ast != nil do is_type = true
		else if type := bit_set_named(base.text); type != nil {
			elements: [dynamic]Value
			for set in sets do append(&elements, evaluate_node(first(set), scope) or_return)
			return or_error(set_of(type, elements[:]), node, "this can't be in a '%s'", base.text)
		}
	}
	if value.ast == nil do value = evaluate_node(base, scope) or_return
	else if len(sets) > 0 && sets[0].text == "" && len(sets) != len(value.record.fields) do return {}, clause_error(node, "'%s' has %d fields", base.text, len(value.record.fields))
	if !has_fields(value.type) do return {}, clause_error(node, "'{...}' only works on a struct")
	for set, next in sets {
		position := next if set.text == "" && is_type else find_field(value.record, set.text)
		if position < 0 || position >= len(value.record.fields) do return {}, clause_error(set, "there is no field '%s' here%s", set.text, similar_field(value, set.text))
		new_value, matches := coerce(evaluate_node(first(set), scope) or_return, value.record.fields[position].type)
		if !matches do return {}, clause_error(set, "the field '%s' has another type", value.record.fields[position].name)
		value = with_field(value, position, new_value)
	}
	return value, true
}

name_of_result :: proc(theorem: ^Theorem) -> string { return theorem.result.name if theorem.result.name != "" else "result" }
