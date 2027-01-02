package main

import "core:fmt"
import "core:slice"
import "core:odin/ast"
import "core:odin/tokenizer"
import "z3"

as_type :: proc(value: Value, type: ^Type, expression: ^ast.Expr) -> (Value, bool) {
	other, ok := coerce(value, type)
	if ok do return other, true
	its := text_of_type(value.type) if value.type != nil && value.kind != .Nil && value.kind != .Literal else "something else"
	return other, unsupported(expression.pos, "%s as a '%s', when it is %s%s%s,", quoted(expression), text_of_type(type), "a '" if its != "something else" else "", its, "'" if its != "something else" else "")
}

or_unsupported :: proc(value: Value, ok: bool, pos: tokenizer.Pos, what: string, args: ..any) -> (Value, bool) {
	if !ok do unsupported(pos, what, ..args)
	return value, ok
}

// Is everything right, if this is the last result of a procedure? For a bool that is true, and for all others nil or the first value of an enum.
is_fine :: proc(value: Value) -> (fine: Term, ok: bool) {
	#partial switch value.kind {
	case .Bool: return value.ast, true
	case .Enum:
		has_zero := false
		for number in value.type.enumeration.numbers do if number == 0 do has_zero = true
		if !has_zero do return nil, false
		equal, ok := binary(.Cmp_Eq, value, zero(value.type))
		return equal.ast, ok
	case .Pointer: return is_nil(value), true
	case .Union:
		if value.record.has_no_nil do return nil, false
		return is_nil(value), true
	}
	return nil, false
}

evaluate_outer :: proc(expression: ^ast.Expr, state: ^State, may_write: bool) -> (value: Value, ok: bool) {
	call, is_call := strip_parens(expression).derived_expr.(^ast.Call_Expr)
	if !is_call || call == verifier.done_call {
		outer := verifier.only_call
		defer verifier.only_call = outer
		verifier.only_call = only_call_in(expression, state) if may_write else nil
		return evaluate(expression, state)
	}
	if node := new_heap_node(call); node != nil do return make_heap_node(call, node, state, may_write)
	switch plain_name(call.expr) {
	case "len", "cap", "new_clone", "string", "cstring", "": return evaluate(expression, state)
	case "make": return evaluate_make(call, state)
	case "size_of": if built_in_called(call) == "size_of" && lookup(state.env[:], "size_of") == nil do return evaluate(expression, state)
	}
	if len(call.args) == 1 && (plain_name(call.args[0]) == "int" || read_enum(plain_name(call.expr)) != nil || declared_integer(plain_name(call.expr)) != nil) || built_in_name(call) != "" do return evaluate(expression, state)
	value = execute_call(call, state, may_write) or_return
	if value.ast == nil do return {}, unsupported(expression.pos, "using a call without a result")
	return value, true
}

// In next(&c) == 0 it doesn't matter what is evaluated first, so the call may change something. What is left of && and of or_else comes first.
only_call_in :: proc(expression: ^ast.Expr, state: ^State) -> ^ast.Call_Expr {
	#partial switch e in without_exit(expression).derived_expr {
	case ^ast.Call_Expr:    return e
	case ^ast.Or_Else_Expr: return only_call_in(e.x, state)
	case ^ast.Binary_Expr:  if e.op.kind == .Cmp_And || e.op.kind == .Cmp_Or do return only_call_in(e.left, state)
	}
	calls := find_all(expression, ^ast.Call_Expr)
	for part in nodes_in(expression) do #partial switch e in part.derived {
	case ^ast.Ternary_If_Expr, ^ast.Ternary_When_Expr, ^ast.Or_Else_Expr: return nil
	case ^ast.Binary_Expr: if e.op.kind == .Cmp_And || e.op.kind == .Cmp_Or do return nil
	case ^ast.Ident:
		is_inside := len(calls) > 0 && e.pos.offset >= calls[0].pos.offset && e.pos.offset < calls[0].end.offset
		if known := lookup(state.env[:], e.name); !is_inside && known != nil && known.value.kind not_in (bit_set[Kind]{.Int, .Sized, .Bool, .Enum}) do return nil
	}
	return calls[0] if len(calls) == 1 else nil
}

/*
In declare(c, expect(c, .Ident).text) the inner call changes c^, and then the outer one gets it. So the inner one can be executed first, if it is the
only one and nothing else in there could depend on what it changes: a pointer to the same variable, a constant, or a number that it doesn't know.
*/
inner_call :: proc(call: ^ast.Call_Expr, state: ^State) -> (inner: ^ast.Call_Expr) {
	is_in :: proc(node, outer: ^ast.Node) -> bool { return node.pos.offset >= outer.pos.offset && node.end.offset <= outer.end.offset }
	for arg in call.args do for one in find_all(arg, ^ast.Call_Expr) do if find_any_procedure(plain_name(one.expr)) != nil {
		if inner != nil && is_in(one, inner) do continue
		if inner != nil do return nil
		inner = one
	}
	if inner == nil do return nil
	names: map[string]bool
	for ident in find_all(inner, ^ast.Ident) do names[ident.name] = true
	for arg in call.args {
		if _, is_pointer := pointed_at(arg, state); is_pointer do continue
		for part in nodes_in(arg) do #partial switch e in part.derived {
		case ^ast.Ternary_If_Expr, ^ast.Ternary_When_Expr, ^ast.Or_Else_Expr, ^ast.Or_Return_Expr, ^ast.Or_Branch_Expr, ^ast.Proc_Lit: return nil
		case ^ast.Binary_Expr: if e.op.kind == .Cmp_And || e.op.kind == .Cmp_Or do return nil
		case ^ast.Ident:
			known := lookup(state.env[:], e.name)
			if is_in(e, inner) || known == nil do continue
			if names[e.name] || is_package_variable(e.name) || known.value.kind not_in (bit_set[Kind]{.Int, .Sized, .Bool, .Enum}) do return nil
		}
	}
	return
}

evaluate_as :: proc(expression: ^ast.Expr, state: ^State, type: ^Type, may_write: bool) -> (value: Value, ok: bool) {
	if has_fields(type) do if lit, ok := strip_parens(expression).derived_expr.(^ast.Comp_Lit); ok && lit.type == nil && len(lit.elems) > 0 {
		return record_literal(lit, type, state)
	}
	if cast_, is_cast := strip_parens(expression).derived_expr.(^ast.Auto_Cast); is_cast {
		value = evaluate(cast_.expr, state) or_return
		if value.type == type do return value, true
		return or_unsupported(convert_number(value, type), expression.pos, "%s", quoted(expression))
	}
	value = evaluate_outer(expression, state, may_write) or_return
	if type != nil && type.kind == .Array && value.type != type do if one, is_one := coerce(value, type.element); is_one do return same_everywhere(type, one), true // x: [4]u8 = 1
	return as_type(value, type, expression)
}

is_make :: proc(expression: ^ast.Expr) -> bool {
	call, is_call := strip_parens(expression).derived_expr.(^ast.Call_Expr)
	return is_call && built_in_called(call) == "make"
}

is_context :: proc(expression: ^ast.Expr) -> bool {
	_, is_one := strip_parens(expression).derived_expr.(^ast.Implicit)
	return is_one || plain_name(expression) == "context"
}

evaluate_make :: proc(call: ^ast.Call_Expr, state: ^State) -> (slice: Value, ok: bool) {
	if len(call.args) > 0 do slice.type = read_type(call.args[0], call.pos) or_return
	if is_map_type(slice.type) && slice.kind == .Record do return zero(slice.type), true
	numbers: [dynamic]Value // the length and the capacity. Which allocator it is doesn't matter.
	for arg in call.args[1:] {
		selector, is_selector := arg.derived_expr.(^ast.Selector_Expr)
		if named, is_named := arg.derived_expr.(^ast.Field_Value); is_named && (plain_name(named.field) == "allocator" || plain_name(named.field) == "loc") || is_selector && is_context(selector.expr) do continue
		if len(numbers) > 0 && slice.kind == .Slice && !slice.type.is_dynamic do continue
		append(&numbers, evaluate_kind(arg, state, .Int) or_return)
	}
	if len(numbers) == 0 && slice.kind == .Slice && slice.type.is_dynamic do return zero(slice.type), true
	if len(numbers) == 0 || len(numbers) > 2 do return {}, unsupported(call.pos, "%s", quoted(call))
	if slice.kind != .Slice do return {}, unsupported(call.pos, "making anything but a slice")
	length := numbers[0]
	if len(numbers) == 2 do has_to_hold(state, at_most(length.ast, numbers[1].ast), call.pos.line, "the capacity of a new array is less than its length")
	has_to_hold(state, at_most(int_const(0), length.ast), call.pos.line, "the length of a new slice is negative")
	assume(state, is_length(length.ast))
	slice.len = length_if(is_length(length.ast), length.ast)
	slice.ast = z3.mk_const_array(z3_context, int_sort, stored(slice.type.element, zero(slice.type.element)))
	slice.memory = new_memory(state)
	return slice, true
}

record_literal :: proc(lit: ^ast.Comp_Lit, type: ^Type, state: ^State) -> (value: Value, ok: bool) {
	if !has_fields(type) || lit.tag != nil || type.record.is_map || find_field(type.record, "#rest") >= 0 do return {}, unsupported(lit.pos, "a literal of this type")
	record := type.record
	if len(lit.elems) > 0 {
		if _, named := lit.elems[0].derived_expr.(^ast.Field_Value); !named && len(lit.elems) != len(record.fields) do return {}, unsupported(lit.pos, "a partial positional struct literal")
	}
	value = zero(type)
	for elem, i in lit.elems {
		part := elem
		position := i
		if named, is_named := elem.derived_expr.(^ast.Field_Value); is_named {
			part = named.value
			position = find_field(record, plain_name(named.field))
		}
		if position < 0 || position >= len(record.fields) do return {}, unsupported(elem.pos, "this field")
		field := evaluate_as(part, state, record.fields[position].type, false) or_return
		may_be_kept(state, field, part) or_return
		value = with_field(value, position, field)
	}
	return value, true
}

evaluate_kind :: proc(expression: ^ast.Expr, state: ^State, kind: Kind) -> (value: Value, ok: bool) {
	value = evaluate(expression, state) or_return
	if value.kind != kind do return {}, unsupported(expression.pos, "%v where %v is expected", value.kind, kind)
	return value, true
}

// string(bytes) == "abc" only looks at the bytes. In a variable it could still change, if somebody writes to them.
evaluate_side :: proc(expression: ^ast.Expr, state: ^State) -> (value: Value, ok: bool) {
	inside, is_text := inside_of_text(expression)
	value = evaluate(inside if is_text else expression, state) or_return
	if is_text do value = text_in(value)
	if !is_text || value.kind == .String do return value, true
	return text_from(value), value.kind == .Slice && value.type.element == type_of_sized(8) || unsupported(expression.pos, quoted(expression))
}

evaluate_guarded :: proc(expression: ^ast.Expr, state: ^State, guard: Term) -> (value: Value, ok: bool) {
	before := state.path
	guarded := and(before, guard)
	state.path = guarded
	value = evaluate(expression, state) or_return
	if state.path == guarded do state.path = before
	else do state.path = either(and(before, not(guard)), state.path)
	return value, true
}

is_declared_in :: proc(theorem: ^Theorem, name: string) -> bool {
	for param in theorem.params do if param.name == name do return true
	return theorem.lit != nil && name in known_local_names(theorem.lit)
}

evaluate :: proc(expression: ^ast.Expr, state: ^State) -> (value: Value, ok: bool) {
	value, ok = evaluate_expression(expression, state)
	if len(verifier.roundings) > 0 do keep_roundings(state.path, expression.pos.line)
	return
}

evaluate_expression :: proc(expression: ^ast.Expr, state: ^State) -> (value: Value, ok: bool) {
	#partial switch e in expression.derived_expr {
	case ^ast.Paren_Expr: return evaluate(e.expr, state)
	case ^ast.Implicit_Selector_Expr: return {type = type_member, special = e.field.name}, true
	case ^ast.Ident:
		if binding := lookup(state.env[:], e.name); binding != nil && binding.ghost_type != nil {
			for ghost in verifier.ghosts do if ghost.name == e.name && is_declared_in(verifier.theorem, e.name) do return {}, not_verified(e.pos.line, "the %s '%s' has the name of a variable in the code, give it another one", "witness" if ghost.is_fixed else "ghost variable", e.name)
			return {}, unsupported(e.pos, "the ghost variable '%s' in the code", e.name)
		}
		must_not_be_nil(state, e.name, e.pos.line)
		value, ok = name_value(state.env[:], e.name)
		if ok {
			if is_gone(value) do return {}, unsupported(e.pos, ABOUT_GONE, e.name)
			place, is_place := value.special.(^Place)
			if is_place && value.kind == .Pointer && !place.is_name do return {}, not_verified(e.pos.line, "'%s' points to a variable that can still change, so it can't be kept in something else or returned", e.name)
			return as_expression(value), true
		}
		if value = constant(e); value.ast != nil do return value, true
		if theorem := find_any_procedure(e.name); theorem != nil {
			why: string
			if value, why, ok = procedure_value(theorem); ok do return
			return {}, unsupported(e.pos, "'%s' as a value, because %s,", name_in_file(e.name), why if why != "" else "of its parameters")
		}
		return {}, unsupported(e.pos, "'%s', which isn't a parameter or a local variable,", e.name)
	case ^ast.Basic_Lit:
		value = constant(e)
		if value.ast == nil do return {}, unsupported(e.pos, "'%s'", e.tok.text)
		return value, true
	case ^ast.Index_Expr:
		if span, found := heap_span_in_code(e.expr, state); found {
			slot := checked_index(e, span.len, state) or_return
			return {type = span.element, ast = element_at(span.ast, heap_slot(span, slot))}, true
		}
		if whole, is_one := map_in_code(e.expr, state) or_return; is_one do return element_of_map(whole, key_in_code(e.index, whole.type, state) or_return), true
		slice, index := evaluate_index(e, state) or_return
		if slice.kind == .String do return known_byte_at(slice, index) or_else {type = type_of_sized(8), ast = element_at(bytes_of(slice).ast, index)}, true
		return element_of(slice, index), true
	case ^ast.Slice_Expr:
		value = as_slice(evaluate_elements(e.expr, state) or_return)
		is_text := value.kind == .String
		if is_text && e.low == nil && e.high == nil do return value, true
		if is_text do value = bytes_of(value)
		if value.kind != .Slice do break
		value.type = unique_type({kind = .Slice, element = value.type.element})
		part := checked_slice(e, value, state) or_return
		return text_from(part) if is_text else part, true
	case ^ast.Selector_Expr:
		if name := plain_name(e.expr); name != "" && lookup(state.env[:], name) == nil {
			if enumeration := read_enum(name); enumeration != nil do return or_unsupported(enum_value(enumeration, e.field.name), e.pos, "'%s', which isn't in the enum,", e.field.name)
		}
		value = evaluate_pointer(e.expr, state) or_return
		if part, found := array_component(value, e.field.name); found do return as_int(part), true
		position := -1
		if value.kind == .Pointer && is_holder(value.record) && has_fields(value.record.fields[0].type) {
			has_to_hold(state, not(is_nil(value)), e.pos.line, fmt.tprintf("a pointer is nil at its field '%s'", e.field.name))
			value = behind(value)
		}
		if value.kind == .Record || value.kind == .Pointer || value.kind == .Row {
			if owner := promoted_by(value.record, e.field.name); owner >= 0 {
				if value.kind == .Pointer do has_to_hold(state, not(is_nil(value)), e.pos.line, fmt.tprintf("a pointer is nil at its field '%s'", value.record.fields[owner].name))
				value = get_field(value, owner)
			}
			position = find_field(value.record, e.field.name)
		}
		if heap_pointer(value.type) {
			has_to_hold(state, not(is_nil(value)), e.pos.line, fmt.tprintf("a pointer is nil at its field '%s'", e.field.name))
			if t := heap_member(value, e.field.name); t != nil && t.kind != .Slice {
				if field, available := heap_read(state.env[:], value, e.field.name); available do return field, true
			}
			return {}, unsupported(e.pos, "a whole heap slice or an unavailable heap field")
		}
		if position < 0 do return {}, unsupported(e.pos, "the field '%s' here", e.field.name)
		if value.kind == .Pointer do has_to_hold(state, not(is_nil(value)), e.pos.line, fmt.tprintf("a pointer is nil at its field '%s'", e.field.name))
		value = get_field(value, position)
		if value.kind == .Slice do must_be_there(state, value, e.pos.line, quoted(e))
		if verifier.defining == nil && has_numbers(value.type) && is_app_of(value.ast, encodings.limits[value.type]) do assume(state, fits_type(value.type, argument(value.ast, 0)))
		return value, true
	case ^ast.Type_Cast:
		operand := evaluate(e.expr, state) or_return
		if operand.kind == .String && e.tok.kind == .Transmute && (code_of(e.type) == "[]u8" || code_of(e.type) == "[]byte") do return bytes_of(operand), true
		type := read_type(e.type, e.pos) or_return
		converted: bool
		if e.tok.kind == .Transmute do value, converted = transmuted(operand, type)
		else do value, converted = convert_number(operand, type)
		if converted do return value, true
	case ^ast.Comp_Lit:
		set_type: ^Type
		if e.type != nil && plain_name(e.type) != "" do set_type = bit_set_named(plain_name(e.type))
		else if e.type != nil do if _, is_set := e.type.derived_expr.(^ast.Bit_Set_Type); is_set do set_type = read_type(e.type, e.pos) or_return
		if e.type == nil || set_type != nil {
			elements := make([]Value, len(e.elems))
			for elem, i in e.elems do elements[i] = evaluate(elem, state) or_return
			literal := Value{type = type_literal, special = elements}
			if e.type == nil do return literal, true
			return or_unsupported(coerce(literal, set_type), e.pos, "this bit set")
		}
		_, is_array := e.type.derived_expr.(^ast.Array_Type)
		if !is_array do if other := read_type(e.type, e.pos) or_else nil; other != nil do is_array = other.kind == .Slice || other.kind == .Array && !other.is_matrix
		if is_array && e.tag == nil do return array_literal(e, state)
		type := read_type(e.type, e.pos) or_return
		if is_map_type(type) do return make_map(e, type, state)
		if type.is_matrix do return matrix_literal(e, type, state)
		return record_literal(e, type, state)
	case ^ast.Call_Expr:
		if e == verifier.done_call do return verifier.done_result, true
		if _, is_directive := e.expr.derived_expr.(^ast.Basic_Directive); is_directive do if value = constant(e); value.type != nil do return value, true
		if name := plain_name(e.expr); len(e.args) == 1 && (name == "string" || name == "cstring") && lookup(state.env[:], name) == nil {
			value = evaluate(e.args[0], state) or_return
			if name == "cstring" do return or_unsupported(coerce(value, cstring_type()), e.pos, "%s, except of a literal without a zero in it,", quoted(e))
			value = text_in(value)
			return value, value.kind == .String || unsupported(e.pos, "%s of bytes that can still change, except in a comparison or a return,", quoted(e))
		}
		if len(e.args) == 1 {
			if limit, is_limit := limit_of_type(plain_name(e.expr), plain_name(e.args[0])); is_limit do return limit, true
			if built_in_called(e) == "size_of" && lookup(state.env[:], "size_of") == nil {
				if size := static_size(e.args[0]); size > 0 do return untyped(int_const(size)), true
				return {}, unsupported(e.pos, "computing %s without a known layout", quoted(e))
			}
			if name := plain_name(e.expr); name != "" && lookup(state.env[:], name) == nil {
				if target := declared_integer(name); target != nil {
					number := evaluate(e.args[0], state) or_return
					return or_unsupported(convert_number(number, target), e.pos, "this integer conversion")
				}
			}
			if enumeration := read_enum(plain_name(e.expr)); enumeration != nil {
				argument := evaluate(e.args[0], state) or_return
				if argument.type == nil || !is_integer_type(argument.type) do return or_unsupported(coerce(argument, type_of_enum(enumeration)), e.pos, "this conversion")
				one, is_there := member_with_number(enumeration, to_zahl(argument).ast)
				has_to_hold(state, is_there, e.pos.line, fmt.tprintf("%s isn't the number of a member of %s", quoted(e.args[0]), name_in_file(enumeration.name)))
				return one, true
			}
			type := union_in_code(e.expr)
			if _, is_pointer := strip_parens(e.expr).derived_expr.(^ast.Pointer_Type); is_pointer do type = read_type(strip_parens(e.expr), e.pos) or_return
			if type != nil do return or_unsupported(coerce(evaluate(e.args[0], state) or_return, type), e.pos, "this conversion")
			if built_in_called(e) == "new_clone" do must_be_only_one(e.args[0], evaluate(e.args[0], state) or_return) or_return
			if built_in_called(e) == "new_clone" do return or_unsupported(pointer_to(evaluate(e.args[0], state) or_return), e.pos, "new_clone of this")
			if built_in_called(e) == "cap" && lookup(state.env[:], "cap") == nil {
				of := evaluate_pointer(e.args[0], state) or_return
				if of.kind != .Slice || !of.is_dynamic do return length_value(length_of(of)), of.kind == .Slice || of.kind == .Array || unsupported(e.pos, "cap of this")
				value = fresh(state, "cap", type_int) // nobody says how much more memory there is
				assume(state, and(at_most(of.len, value.ast), is_length(value.ast)))
				return value, true
			}
			if built_in_called(e) == "len" && lookup(state.env[:], "len") == nil {
				if name := plain_name(e.args[0]); name != "" && lookup(state.env[:], name) == nil {
					if n, fixed := global_array_length(name); fixed do return int_value(int_const(n)), true
				}
				if span, found := heap_span_in_code(e.args[0], state); found do return length_value(span.len), true
				length := length_of(evaluate_pointer(e.args[0], state) or_return)
				if length == nil do return {}, unsupported(e.pos, "the length of this")
				return length_value(length), true
			}
		}
		if selector, is_selector := strip_parens(e.expr).derived_expr.(^ast.Selector_Expr); is_selector {
			if plain_name(selector.expr) == "strings" && selector.field.name == "concatenate" && imports_strings() && len(e.args) == 1 {
				return evaluate_concatenate(e, state)
			}
		}
		if name := built_in_name(e); name != "" {
			arguments := make([]Value, len(e.args))
			for arg, i in e.args do arguments[i] = evaluate(arg, state) or_return
			// For constants Odin takes the lower one then, and at run time the upper one.
			if name == "clamp" && len(arguments) == 3 do if in_order, comparable := binary(.Lt_Eq, arguments[1], arguments[2]); comparable do has_to_hold(state, in_order.ast, e.pos.line, "the lower limit of clamp is above the upper one")
			known: bool
			value, known, ok = built_in_call(name, arguments)
			if known && ok do return
			return {}, unsupported(e.pos, "'%s' on these types", name)
		}
		value = execute_call(e, state, e == verifier.only_call) or_return
		if value.ast == nil do return {}, unsupported(e.pos, "using a call without a result")
		return value, true
	case ^ast.Deref_Expr:
		pointer := evaluate_pointer(e.expr, state) or_return
		if pointer.kind == .Slice && pointer.type.is_dynamic || is_variable_of_caller(plain_name(e.expr), state) do return pointer, true
		if pointer.kind != .Pointer || heap_pointer(pointer.type) do break
		has_to_hold(state, not(is_nil(pointer)), e.pos.line, "a pointer is nil at its '^'")
		return behind(pointer), true
	case ^ast.Type_Assertion:
		is_there: Term
		value, is_there = read_variant(e, state) or_return
		has_to_hold(state, is_there, e.pos.line, fmt.tprintf("%s isn't there", quoted(e)))
		return value, true
	case ^ast.Unary_Expr:
		if e.expr == nil do break
		operand := evaluate(e.expr, state) or_return
		if e.op.kind == .And && operand.kind == .Slice && operand.type.is_dynamic && plain_name(e.expr) != "" do return operand, true
		if e.op.kind == .And {
			_, is_literal := strip_parens(e.expr).derived_expr.(^ast.Comp_Lit)
			_, is_variable := place_of(e.expr, state)
			if is_literal do return {}, not_verified(e.pos.line, "'&' on a struct literal is a pointer into this procedure. Give it a name with 'p := %s', or write new_clone() if it has to last", quoted(e)[1:len(quoted(e))-1])
			if is_variable do return {}, not_verified(e.pos.line, "%s points to a variable that can still change, so it can't be kept in something else or returned", quoted(e))
			return or_unsupported(pointer_to(operand), e.pos, "%s", quoted(e))
		}
		verifier.calculating = {node = e, line = e.op.pos.line}
		return or_unsupported(unary(e.op.kind, operand), e.pos, "'%s' on this type", e.op.text)
	case ^ast.Binary_Expr:
		for side, i in ([2]^ast.Expr{e.left, e.right}) do if other := strip_parens(e.right if i == 0 else e.left); plain_name(other) == "nil" && (e.op.kind == .Cmp_Eq || e.op.kind == .Not_Eq) {
			is_nil := is_nil_here(state, plain_name(side))
			if _, is_variable := pointed_at(side, state); is_nil == nil && is_variable && !is_variable_of_caller(plain_name(side), state) do is_nil = false_formula // &x
			if is_nil != nil {
				return bool_value(is_nil if e.op.kind == .Cmp_Eq else not(is_nil)), true
			}
		}
		left := evaluate_side(e.left, state) or_return
		right: Value
		if e.op.kind == .In || e.op.kind == .Not_In do if whole, is_one := map_in_code(e.right, state) or_return; is_one do return or_unsupported(binary(e.op.kind, left, whole), e.op.pos, "this key")
		switch {
		case e.op.kind == .Cmp_And && left.kind == .Bool: right = evaluate_guarded(e.right, state, left.ast) or_return
		case e.op.kind == .Cmp_Or && left.kind == .Bool:  right = evaluate_guarded(e.right, state, not(left.ast)) or_return
		case: right = evaluate_side(e.right, state) or_return
		}
		must_be_divisible(state, e.op.kind, left, right, e.op.pos.line)
		if (e.op.kind == .In || e.op.kind == .Not_In) && left.kind == .Int && right.kind == .Bit_Set {
			in_range := and(at_most(int_const(i64(right.lowest)), left.ast), less(left.ast, int_const(i64(right.lowest + right.length))))
			has_to_hold(state, in_range, e.op.pos.line, "this can't be in the set at all")
		}
		if left.type == type_written && right.kind == .Real || right.type == type_written && left.kind == .Int && is_number(left.ast) || left.type == type_written && right.kind == .Int && is_number(right.ast) {
			if value = written_result(e.op.kind, left, right); value.ast != nil do return value, true
		}
		value, ok = compare(state, e.op.kind, left, right)
		verifier.calculating = {node = e, line = e.op.pos.line}
		if !ok do value, ok = binary(e.op.kind, left, right)
		if !ok || left.kind == .Record && has_pointer(left.type) || (left.kind == .String && e.op.kind == .Add) { // two structs are the same if their pointers are, not what these point to
			return {}, unsupported(e.op.pos, "'%s' on these types", e.op.text)
		}
		return
	case ^ast.Tag_Expr:
		if e.op.text == DEFAULT || e.op.text == DEFAULT_WITH_TYPE do return default_value(e.expr, e.op.text == DEFAULT_WITH_TYPE)
	case ^ast.Or_Else_Expr:
		parts := evaluate_results(e.x, state, 2, may_write = strip_parens(e.x) == verifier.only_call) or_return
		fine, is_known := is_fine(parts[1])
		if !is_known do return {}, unsupported(e.x.pos, "or_else with this kind of last result")
		y := evaluate_guarded(e.y, state, not(fine)) or_return
		value, ok = choose(bool_value(fine), parts[0], y)
		if ok do return
	case ^ast.Or_Return_Expr, ^ast.Or_Branch_Expr:
		values := evaluate_results(expression, state, 1, may_write = without_exit(expression) == verifier.only_call) or_return
		return values[0], true
	case ^ast.Ternary_If_Expr:
		condition := evaluate_kind(e.cond, state, .Bool) or_return
		x := evaluate_guarded(e.x, state, condition.ast) or_return
		y := evaluate_guarded(e.y, state, not(condition.ast)) or_return
		value, ok = choose(condition, x, y)
		if ok do return
	}
	return {}, unsupported(expression.pos, quoted(expression))
}

default_value :: proc(expression: ^ast.Expr, gives_type: bool) -> (value: Value, ok: bool) {
	state := State{path = true_formula}
	if !gives_type do return evaluate(expression, &state)
	if value = inferred_default(expression); value.type != nil do return value, true
	return fresh(&state, "default", unknown_type("default")), true
}

// Discover the type without allocating Z3 constructors in the loader's
// context. Each verifier worker creates its own terms when it needs them.
enum_default :: proc(expression: ^ast.Expr) -> (^Enumeration, string) {
	if selector, ok := strip_parens(expression).derived_expr.(^ast.Selector_Expr); ok {
		if enumeration := read_enum(plain_name(selector.expr)); enumeration != nil {
			name := selector.field.name
			if name in enumeration.aliases || slice.contains(enumeration.members, name) do return enumeration, name
		}
	}
	return nil, ""
}

type_of_default :: proc(expression: ^ast.Expr) -> ^Type {
	if enumeration, _ := enum_default(expression); enumeration != nil do return type_of_enum(enumeration)
	type := inferred_default(expression).type
	if type == nil do type = constant(expression).type
	return type if type != nil else unknown_type("default")
}

// A parameter declared with r := 'a' has the same width as a local declared that way.
inferred_default :: proc(expression: ^ast.Expr) -> Value {
	if enumeration, member := enum_default(expression); enumeration != nil do return enum_value(enumeration, member) or_else {}
	value := constant(expression)
	if value.type == nil do return {}
	return with_default_type(value, expression) or_else {}
}

evaluate_concatenate :: proc(call: ^ast.Call_Expr, state: ^State) -> (value: Value, ok: bool) {
	lit, is_lit := strip_parens(call.args[0]).derived_expr.(^ast.Comp_Lit)
	if !is_lit || lit.type != nil || lit.tag != nil do return {}, unsupported(call.pos, "anything but strings.concatenate({x, y, ...})")
	value = string_literal(`""`) or_return
	for elem, i in lit.elems {
		part := evaluate_kind(elem, state, .String) or_return
		value = part if i == 0 else concat(value, part)
	}
	return value, true
}

imports_strings :: proc() -> bool {
	for declaration in verifier.file.imports {
		if declaration.relpath.text == `"core:strings"` do return declaration.name.text == "" || declaration.name.text == "strings"
	}
	return false
}

number_of_results :: proc(call: ^ast.Call_Expr) -> (most: int) {
	for callee in called_by(call, nil) do most = max(most, len(callee.results))
	return
}

// {1, 2, 3} | {.North = 1, .East = 2} | {0..=3 = 1, 7 = 5}, where the ones without a value are zero. Then [?]T gets its length too.
array_literal :: proc(lit: ^ast.Comp_Lit, state: ^State) -> (value: Value, ok: bool) {
	type: ^Type
	array, is_array := lit.type.derived_expr.(^ast.Array_Type)
	is_counted := is_array && array.len != nil && counts_elements(array.len)
	if is_counted do type = unique_type({kind = .Slice, element = read_element(array.elem, lit.pos) or_return})
	else do type = read_type(lit.type, lit.pos) or_return
	value = zero(type)
	next, length, has_keys := 0, 0, false
	for elem in lit.elems {
		given, from, to := elem, next, next
		if named, is_named := elem.derived_expr.(^ast.Field_Value); is_named {
			given, has_keys = named.value, true
			from, to, ok = positions_of(type, named.field, state)
			if !ok do return {}, unsupported(named.field.pos, "%s as the place of an element", quoted(named.field))
		}
		if type.kind == .Array && to >= type.length do return {}, unsupported(elem.pos, "an element behind the end of the array")
		// All results of f() in sum(1, f()), where the code has sum(xs: ..int), see put_together()
		if call, is_call := strip_parens(given).derived_expr.(^ast.Call_Expr); is_call && type.kind == .Slice && !has_keys && number_of_results(call) > 1 {
			for result in fields_of(evaluate_outer(given, state, false) or_return) {
				value.ast = with_element(value.ast, int_const(i64(next)), stored(value.type.element, as_type(result, type.element, given) or_return))
				next += 1
			}
			length = next
			continue
		}
		item := evaluate_as(given, state, type.element, false) or_return
		may_be_kept(state, item, given, is_element = true) or_return
		for i in from..=to do value.ast = with_element(value.ast, int_const(i64(i)), stored(value.type.element, item))
		next = to + 1
		length = max(length, next)
	}
	if type.kind == .Array do return value, len(lit.elems) == 0 || has_keys || length == type.length || unsupported(lit.pos, "%d elements for %s", length, text_of_type(type))
	value.len = int_const(i64(length))
	if length > 0 && !is_counted { // In a loop it is the same memory in each round.
		is_in_loop := false
		for target in verifier.jump_targets do is_in_loop ||= target.kind == .Loop && !type.is_dynamic
		value.memory = int_const(IN_ARRAYS) if is_in_loop else new_memory(state, is_on_stack = !type.is_dynamic)
	}
	if is_counted do value = {type = unique_type({kind = .Array, element = type.element, length = length}), ast = value.ast}
	return value, true
}

counts_elements :: proc(length: ^ast.Expr) -> bool { mark, is_mark := length.derived_expr.(^ast.Unary_Expr); return is_mark && mark.op.kind == .Question }

positions_of :: proc(type: ^Type, places: ^ast.Expr, state: ^State) -> (from, to: int, ok: bool) {
	MOST :: 1 << 16
	left, right := places, places
	range, is_range := strip_parens(places).derived_expr.(^ast.Binary_Expr)
	is_range &&= range.op.kind == .Range_Half || range.op.kind == .Range_Full || range.op.kind == .Ellipsis
	if is_range do left, right = range.left, range.right
	low := known_number(position_in(type, evaluate(left, state) or_return) or_return) or_return
	high := known_number(position_in(type, evaluate(right, state) or_return) or_return) or_return
	if is_range && range.op.kind == .Range_Half do high -= 1
	return int(low), int(high), low >= 0 && high < MOST
}

length_of :: proc(value: Value, sure: ^Bounds = nil) -> Term {
	value := text_in(value)
	if value.kind == .Array do return int_const(i64(value.length))
	if is_pointer_to_array(value) do return int_const(i64(type_behind(value.type).length))
	if is_map(value) do return number_of_keys(value)
	if value.kind == .String {
		bytes, is_known := known_bytes_of(value.ast)
		return int_const(i64(len(bytes))) if is_known else bytes_of(value, sure).len
	}
	return value.len
}

// The addresses aren't known: the same one has the same struct behind it, but nothing is known about different ones.
compare :: proc(state: ^State, op: tokenizer.Token_Kind, left, right: Value) -> (value: Value, ok: bool) {
	if op != .Cmp_Eq && op != .Not_Eq || (left.kind == .Record || left.kind == .Union && right.kind != .Nil) && has_pointer(left.type) do return
	if left.kind != .Pointer || right.kind != .Pointer || heap_pointer(left.type) do return binary(op, left, right)
	equal := binary(.Cmp_Eq, left, right) or_return
	same := fresh(state, "same", type_bool)
	assume(state, implies(same.ast, equal.ast))
	assume(state, implies(and(is_nil(left), is_nil(right)), same.ast))
	return same if op == .Cmp_Eq else bool_value(not(same.ast)), true
}

intrinsic_name :: proc(call: ^ast.Call_Expr, state: ^State) -> string {
	sel, selected := strip_parens(call.expr).derived_expr.(^ast.Selector_Expr)
	if !selected do return ""
	name := plain_name(sel.expr)
	if name == "" || lookup(state.env[:], name) != nil do return ""
	if source := source_of(call.pos.line); source != nil do for other in source.imports {
		if other.name == name && other.path == "base:intrinsics" do return sel.field.name
	}
	return ""
}

// The overflow intrinsics return both the wrapped value and a flag.
// Without wrap, x+y < x and x-y > x are each equivalent to y < 0.
// A wrap reverses that comparison, including for the smallest signed y.
evaluate_overflow :: proc(call: ^ast.Call_Expr, state: ^State, op: tokenizer.Token_Kind) -> (values: []Value, ok: bool) {
	x := evaluate_outer(call.args[0], state, false) or_return
	y := evaluate_outer(call.args[1], state, false) or_return
	x, y = with_same_type(x, y)
	if x.type != y.type || x.kind != .Sized && x.kind != .Int || x.unbounded || y.unbounded {
		return {}, unsupported(call.pos, "%s on these types", intrinsic_name(call, state))
	}
	if op == .Mul {
		// A double-width product is exact. Overflow means that extending
		// the truncated result cannot recover the original product.
		if !with_bits_only() do return
		t := x.type if x.kind == .Sized else type_of_sized(64, true)
		a := convert_number(x, t) or_return
		b := convert_number(y, t) or_return
		width := t.length
		left := resize_bits(a.ast, width, 2*width, t.is_signed)
		right := resize_bits(b.ast, width, 2*width, t.is_signed)
		product := z3.mk_bvmul(z3_context, left, right)
		low := resize_bits(product, 2*width, width)
		wrapped := convert_number(bits_value(t, low), x.type) or_return
		overflow := not(equal(product, resize_bits(low, width, 2*width, t.is_signed)))
		if width == 128 && t.is_signed do verifier.checked_words[overflow] = {op, a.ast, b.ast, low}
		values = make([]Value, 2)
		values[0], values[1] = wrapped, bool_value(overflow)
		return values, true
	}
	result := binary(op, x, y) or_return
	flag := binary(.Lt if op == .Add else .Gt, result, x) or_return
	if x.kind == .Int || x.is_signed {
		negative := binary(.Lt, y, zero(y.type)) or_return
		flag = bool_value(not(equal(flag.ast, negative.ast)))
	}
	values = make([]Value, 2)
	if x.kind == .Sized && x.length == 128 && x.is_signed do verifier.checked_words[flag.ast] = {op, x.ast, y.ast, result.ast}
	values[0], values[1] = result, flag
	return values, true
}

must_be_divisible :: proc(state: ^State, op: tokenizer.Token_Kind, left, right: Value, line: int) {
	if op != .Quo && op != .Mod && op != .Mod_Mod do return
	if left.kind == .Array || right.kind == .Array {
		length := left.length if left.kind == .Array else right.length
		for i in 0..<min(length, MOST_IN_VECTOR) do must_be_divisible(state, op, element_or_all(left, i), element_or_all(right, i), line)
		return
	}
	if ieee_float(left.type) || ieee_float(right.type) do return // IEEE division by zero produces an infinity or NaN
	if is_complex(right.type) {
		is_zero := true_formula
		for part in fields_of(right) do is_zero = and(is_zero, equal(part.ast, real_zero()))
		if !ieee_float(part_of_complex(right.type)) do has_to_hold(state, not(is_zero), line, "there is a division by zero")
		return
	}
	if left.kind == .Real || right.kind == .Real {
		if divisor, is_real := to_real(right, type_real); is_real do has_to_hold(state, not(equal(divisor.ast, real_zero())), line, "there is a division by zero")
		return
	}
	is :: proc(value: Value, n: i128) -> Term {
		if is_bits(value.type) do return equal(value.ast, int_to_bits(big_number(n), value.type))
		same, ok := binary(.Cmp_Eq, value, untyped(big_number(n)))
		return same.ast if ok else false_formula
	}
	x, y := with_same_type(left, right)
	if !is_integer_type(x.type) || x.type != y.type do return // binary() refuses it
	has_to_hold(state, not(is(y, 0)), line, "there is a division by zero")
	smallest, minus_one := is(x, limits_of(x.type).low), is(y, -1)
	if is_unknown_number(x.type) { // without a sign it has no -1
		low, _ := limits_of_unknown(x.type)
		smallest, minus_one = equal(x.ast, low), equal(y.ast, int_const(-1))
	}
	if limits_of(x.type).low < 0 do must_be_true(state, not(and(smallest, minus_one)), line, step(fmt.tprintf("the smallest %s is divided by -1", text_of_type(x.type))))
}

is_pointer_to_array :: proc(value: Value) -> bool { return value.type != nil && value.kind == .Pointer && !is_map(value) && !heap_pointer(value.type) && type_behind(value.type).kind == .Array }

// p[i], p[1:] and 'for x in p' also work if p is a pointer to an array.
evaluate_elements :: proc(expression: ^ast.Expr, state: ^State) -> (value: Value, ok: bool) {
	value = evaluate_pointer(expression, state) or_return
	if !is_pointer_to_array(value) do return value, true
	has_to_hold(state, not(is_nil(value)), expression.pos.line, fmt.tprintf("the pointer %s is nil", quoted(expression)))
	return behind(value), true
}

evaluate_index :: proc(element: ^ast.Index_Expr, state: ^State) -> (slice: Value, index: Term, ok: bool) {
	slice = evaluate_elements(element.expr, state) or_return
	length := length_of(slice)
	if length == nil do return {}, {}, unsupported(element.pos, "indexing this")
	if slice.kind == .Array && slice.type.enumeration != nil {
		key := evaluate(element.index, state) or_return
		index, ok = position_in(slice.type, key)
		return slice, index, ok || unsupported(element.index.pos, "%s as an index", quoted(element.index))
	}
	index = checked_index(element, length, state) or_return
	return slice, index, true
}

// In an [Enum]T the element of a member is where its number is, counted from the lowest one.
position_in :: proc(type: ^Type, key: Value) -> (position: Term, ok: bool) {
	if type.kind != .Array || type.enumeration == nil do return (convert_number(key, type_int) or_return).ast, true
	member := coerce(key, type_of_enum(type.enumeration)) or_return
	return simplified(sub(number_of_member(member).ast, int_const(i64(type.lowest)))), true
}

checked_index :: proc(element: ^ast.Index_Expr, length: Term, state: ^State) -> (index: Term, ok: bool) {
	number, fits := convert_number(evaluate(element.index, state) or_return, type_int)
	if !fits do return nil, unsupported(element.index.pos, "%s as an index", quoted(element.index))
	index = number.ast
	in_bounds := and(at_most(int_const(0), index), less(index, length))
	has_to_hold(state, in_bounds, element.pos.line, fmt.tprintf("an index of %s is out of bounds", quoted(element.expr)))
	return index, true
}

built_in_name :: proc(call: ^ast.Call_Expr) -> string {
	name, is_own := name_of_odin(strip_parens(call.expr))
	return name if is_own else built_in_behind(plain_name(call.expr))
}
