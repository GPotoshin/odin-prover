package main

import "base:intrinsics"
import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:reflect"
import "core:slice"
import "core:strconv"
import "z3"

Special :: union {
	string,
	^Choice,
	^Pending_Word,
	Term, // where a .Slice begins in the one that it is a part of
	[]Value,
	^Type, // that is given for $T: typeid
	^Place, // of a variable, where the name for this stands for a part of another one, see places.odin
	^Ast_Node, // the 1/2 in a clause that this 0 comes from
}

Value :: struct {
	using type: ^Type,
	ast: Term, // one for Z3 in case of a slice, an array or a map
	len: Term,
	special: Special,
	unbounded: bool, // an integer that only exists in clauses and never overflows
	negative_zero: bool, // sign of an untyped 0.0 before it becomes a float
	is_untyped: bool, // like 1 << 7, see untyped()
	memory: Term, // the number of what a slice is in, if that is known, see slices_in_structs.odin
	is_loose: bool, // a slice in a struct or in the definition of a pred, so its numbers have to go through as_int()
}

Choice :: struct {
	condition: Term,
	then, otherwise: Value,
}

Binding :: struct {
	name: string,
	value: Value,
	ghost_type: ^Type,
	later: ^ast.Stmt, // of a defer, see leave_scope()
	is_copy: bool, // something else has the same maps, see must_be_only_one()
	is_of_caller: bool, // it is a pointer to a variable of the caller, and the value is what that has
	is_nil: Term, // and when the pointer is nil instead, see can_get_nil(). Nothing if it isn't a pointer: a variable of a package can be a union
}

coerce :: proc(value: Value, type: ^Type) -> (result: Value, ok: bool) {
	result, ok = fitting(value, type)
	result.is_untyped = false
	return
}

fitting :: proc(value: Value, type: ^Type) -> (result: Value, ok: bool) {
	if type != nil && value.type != nil && type.kind == .Slice && value.type.kind == .Slice && value.type.is_dynamic && !type.is_dynamic && value.type.element == type.element {
		same := value
		same.type = type
		return same, true
	}
	type := type_int if type.kind == .Int else type
	if type.kind == .Unknown && type.unknown.is_opaque && value.type != type do return zero(type) if value.kind == .Nil else {type = type, ast = fresh_constant("opaque", sort_of(type))}, true
	if value.kind == .Nil && type.kind == .Enum && slice.contains(type.enumeration.numbers, 0) do return zero(type), true // return nil, when the error is an enum
	if (value.kind == .Nil && (type.kind == .Pointer || type.kind == .Slice || type.kind == .Map || type.kind == .Procedure)) || value.kind == .Literal && type.kind == .Slice && len(value.special.([]Value)) == 0 do return zero(type), true
	if value.kind == .Literal && is_list(type) do return list_of_values(type, value.special.([]Value))
	if type.kind == .Union && value.type != type do return to_union(value, type)
	if is_complex(type) && value.type != type do return to_complex(value, type)
	has_same_elements := value.kind == .Slice || value.kind == .Array
	if has_same_elements && type.kind == .Map do has_same_elements = value.type.element == type.element || !verifier.is_ieee && is_float(value.type.element) && type.element == type_real
	if type.kind == .Real do return to_real(value, type)
	if type.kind == .Map && has_same_elements do return {type = type, ast = value.ast}, true
	if value.kind == .Member && type.kind == .Enum {
		choice, is_choice := value.special.(^Choice)
		if !is_choice do return enum_value(type.enumeration, value.special.(string))
		then, then_ok := coerce(choice.then, type)
		otherwise, otherwise_ok := coerce(choice.otherwise, type)
		if !then_ok || !otherwise_ok do return value, false
		return {type = type, ast = if_then_else(choice.condition, then.ast, otherwise.ast)}, true
	}
	if value.kind == .Int && type.kind == .Sized {
		if _, pending := value.special.(^Pending_Word); pending && value.is_untyped do return convert_number(value, type)
		if number, fits := known_number_as(value, type); fits do return number, true
		if value.is_untyped && !is_number(value.ast) do return convert_number(value, type) // it was calculated as an int, see binary()
	}
	if value.kind == .Int && value.is_untyped && is_unknown_number(type) do return convert_number(value, type)
	if value.kind == .Literal {
		elements := value.special.([]Value)
		if type.kind == .Bit_Set do return set_of(type, elements)
		if len(elements) == 0 && type.kind != .Slice do return zero(type), true
		if type.kind == .Record && len(elements) == len(type.record.fields) {
			fields := make([]Value, len(elements))
			for &field, i in fields do field = coerce(elements[i], type.record.fields[i].type) or_return
			return make_struct(type, fields), true
		}
		if type.kind == .Slice {
			slice := zero(type)
			slice.len = int_const(i64(len(elements)))
			for element, i in elements do slice.ast = with_element(slice.ast, int_const(i64(i)), stored(type.element, coerce(element, type.element) or_return))
			return slice, true
		}
		if type.kind == .Array && len(elements) == type.length {
			array := zero(type)
			for element, i in elements {
				fitting := coerce(element, type.element) or_return
				array.ast = with_element(array.ast, int_const(i64(i)), stored(type.element, fitting))
			}
			return array, true
		}
	}
	return value, value.type == type
}

without_type :: proc(value: Value) -> bool {
	return value.type != nil && (value.kind == .Nil || value.kind == .Member || value.kind == .Literal)
}

variable_value :: proc(type: ^Type, a: Term) -> Value {
	range := type.range
	type := type_int if type.kind == .Int else type
	if is_float(type) do note_floats()
	return {type = type, ast = a, unbounded = range != .Int}
}

name_value :: proc(env: []Binding, name: string) -> (value: Value, ok: bool) {
	if binding := lookup(env, name); binding != nil do return binding.value, true
	switch name {
	case "true":  return bool_value(true_formula), true
	case "false": return bool_value(false_formula), true
	case "nil":   return {type = type_nil}, true
	}
	return
}

int_value :: proc(a: Term) -> Value { return {type = type_int, ast = a} }
bool_value :: proc(a: Term) -> Value { return {type = type_bool, ast = a} }

string_literal :: proc(text: string) -> (value: Value, ok: bool) {
	content, _, err := strconv.unquote_string(text)
	if err != nil do return
	chars := make([]u32, len(content))
	for &char, i in chars do char = u32(content[i])
	return {type = type_string, ast = z3.mk_u32string(z3_context, u32(len(chars)), raw_data(chars))}, true
}

int_literal :: proc(text: string) -> (value: Value, ok: bool) {
	n, parsed := strconv.parse_u128(text)
	return untyped(big_number(i128(n))), parsed && len(text) <= 40 && n < u128(max(i128))
}

// A number without a type is exact, however large it is in between: (1 << 64) >> 63 is 2. It takes the type of what it is used with.
untyped :: proc(a: Term) -> Value {
	_, fits_in_int := known_number(a)
	return {type = type_int, ast = a, unbounded = !fits_in_int, is_untyped = true}
}

// What Odin calculates while it compiles, or nothing. With a type, like SMALL: u8 : 200, it has that one wherever it is used.
constant :: proc(expression: ^ast.Expr, depth := 0) -> (value: Value) {
	if depth > 20 do return
	ok: bool
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Basic_Lit:
		#partial switch e.tok.kind {
		case .Integer: value, ok = int_literal(e.tok.text)
		case .Float:   if value, ok = float_literal(e.tok.text); ok && value.kind == .Real do value = as_in_code(value)
		case .String:  value, ok = string_literal(e.tok.text)
		case .Rune:    value, ok = rune_literal(e.tok.text)
		case .Imag:    value, ok = complex_literal(e.tok.text)
		}
	case ^ast.Ident:
		declaration, at := declaration_of(e.name)
		if declaration == nil {
			value, ok = name_value(nil, e.name)
			if !ok do value, ok = constant_of_build(e.name)
			if !ok do if table := read_only_value(e.name); table != nil do value = with_default_type(constant(table, depth + 1), table) or_else {}
			ok ||= value.type != nil
			break
		}
		value = constant(declaration.values[at], depth + 1)
		if declaration.type == nil || value.type == nil do return value
		type := read_type(declaration.type, declaration.pos) or_else nil
		if type != nil do value, ok = with_type(value, type)
	case ^ast.Comp_Lit:
		// Without any variables only a constant can be in there. A table that is read in a loop is only made once.
		if depth == 0 || e.type == nil do return
		if known, is_known := verifier.literals[e]; is_known do return known
		be_quiet()
		nowhere := State{path = true_formula}
		value, ok = evaluate(e, &nowhere)
		if ok do verifier.literals[e] = value
	case ^ast.Unary_Expr:
		if e.expr == nil do return // [?]int
		value = constant(e.expr, depth + 1)
		if value.type != nil do value, ok = unary(e.op.kind, value)
	case ^ast.Implicit_Selector_Expr: value, ok = {type = type_member, special = e.field.name}, true
	case ^ast.Selector_Expr:
		if enumeration, member := enum_default(e); enumeration != nil do value, ok = enum_value(enumeration, member)
	case ^ast.Call_Expr:
		if directive, is_directive := e.expr.derived_expr.(^ast.Basic_Directive); is_directive && directive.name == "config" && len(e.args) == 2 do return constant(e.args[1], depth + 1) // as in a build without -define
		if len(e.args) != 1 do return
		if built_in_called(e) == "len" do if table := find_declaration(plain_name(e.args[0])); table != nil {
			if whole := constant(e.args[0]); whole.type != nil do if length := length_of(whole); length != nil && is_number(length) do return untyped(length)
			return
		}
		name := plain_name(e.expr)
		if value, ok = limit_of_type(name, plain_name(e.args[0])); ok do break
		// Local constants can be moved to file scope before verification.
		if built_in_called(e) == "size_of" do if size := static_size(e.args[0]); size > 0 do return untyped(int_const(size))
		type := basic_type(name) if find_declaration(name) == nil else declared_integer(name)
		if type != nil do value = constant(e.args[0], depth + 1)
		if value.type != nil do value, ok = with_type(value, type)
	case ^ast.Binary_Expr:
		left, right := constant(e.left, depth + 1), constant(e.right, depth + 1)
		if left.type == nil || right.type == nil do return
		if left.kind == .Real || right.kind == .Real do value = written_result(e.op.kind, left, right)
		if value.type != nil do ok = true
		else do value, ok = binary(e.op.kind, left, right)
	}
	return value if ok && (value.ast != nil || value.type == type_member) else {}
}

with_type :: proc(value: Value, type: ^Type) -> (result: Value, ok: bool) {
	if result, ok = coerce(value, type); ok do return
	return convert_number(value, type)
}

// x := 'a' is a rune, x := 0.5 an f64 and x := 1 << n an int
with_default_type :: proc(value: Value, expression: ^ast.Expr) -> (result: Value, ok: bool) {
	is_rune :: proc(expression: ^ast.Expr, depth := 0) -> bool {
		if depth > 20 do return false
		#partial switch e in strip_parens(expression).derived_expr {
		case ^ast.Basic_Lit: return e.tok.kind == .Rune
		case ^ast.Ident: declaration, at := declaration_of(e.name); return declaration != nil && is_rune(declaration.values[at], depth + 1)
		case ^ast.Unary_Expr: return is_rune(e.expr, depth + 1)
		case ^ast.Binary_Expr: return is_rune(e.left, depth + 1) || e.op.kind != .Shl && e.op.kind != .Shr && is_rune(e.right, depth + 1)
		}
		return false
	}
	if value.type == type_written do return to_real(value, type_f64)
	if is_complex(value.type) && value.type.record.name == "complex" do return to_complex(value, complex_type("complex128"))
	if !value.is_untyped do return value, true
	return coerce(value, basic_type("rune") if is_rune(expression) else type_int)
}

is_known_inside :: proc(a: Term, limits: Interval) -> bool {
	n, is_known := known_integer(a)
	return is_known && is_inside({n, n}, limits)
}

// a op b for known numbers, or nil. However large they are, the result is the exact one.
known_result :: proc(op: tokenizer.Token_Kind, a, b: Term) -> Term {
	x, x_known := known_integer(a)
	y, y_known := known_integer(b)
	if !x_known || !y_known do return nil
	n: i128
	too_big := false
	#partial switch op {
	case .Add: n, too_big = intrinsics.overflow_add(x, y)
	case .Sub: n, too_big = intrinsics.overflow_sub(x, y)
	case .Mul: n, too_big = intrinsics.overflow_mul(x, y)
	case .Quo: if y == 0 do return nil; n = x / y
	case .Mod: if y == 0 do return nil; n = x % y
	case .Mod_Mod: if y == 0 do return nil; n = x %% y
	case .And: n = x & y
	case .Or: n = x | y
	case .Xor: n = x ~ y
	case .And_Not: n = x &~ y
	case .Shl:
		if y < 0 || y > 126 do return nil
		n = x << uint(y)
		too_big = n >> uint(y) != x
	case .Shr: if y < 0 do return nil; n = x >> uint(min(y, 127))
	case: return nil
	}
	return nil if too_big || abs(n) > LARGEST_KNOWN else big_number(n)
}

// a.x and a.r are a[0], and a.zyx is another array.
array_component :: proc(array: Value, field: string) -> (element: Value, ok: bool) {
	if array.type == nil || len(field) > 4 do return
	places := make([]Term, len(field))
	for &place, i in places do place = int_const(i64(component_named(array.type, field[i:][:1]) or_return))
	return chosen_elements(array, places), len(field) > 0
}

component_named :: proc(type: ^Type, name: string) -> (position: int, ok: bool) {
	if type.kind != .Array || type.length > 4 || type.enumeration != nil || len(name) != 1 do return
	for names in ([2]string{"xyzw", "rgba"}) do for i in 0..<type.length do if names[i] == name[0] do return i, true
	return
}

// One of them is that element, and several are an array.
chosen_elements :: proc(array: Value, places: []Term) -> Value {
	at :: proc(array: Value, place: Term) -> Value { return {type = array.type.element, ast = element_at(array.ast, place)} }
	if len(places) == 1 do return at(array, places[0])
	chosen := zero(unique_type({kind = .Array, element = array.type.element, length = len(places)}))
	for place, i in places do chosen.ast = with_element(chosen.ast, int_const(i64(i)), as_int(at(array, place)).ast)
	return chosen
}

same_everywhere :: proc(type: ^Type, element: Value) -> Value { return {type = type, ast = z3.mk_const_array(z3_context, sort_of(key_of(type)), stored(type.element, element))} }

key_of :: proc(type: ^Type) -> ^Type { return type.key if type.key != nil else type_int }

MOST_IN_VECTOR :: 32

element_or_all :: proc(value: Value, i: int) -> Value { return as_int({type = value.type.element, ast = element_at(value.ast, int_const(i64(i)))}) if value.kind == .Array else value }

// a + b, a * 2 and -a are for each element
for_each_element :: proc(op: tokenizer.Token_Kind, left, right: Value) -> (value: Value, ok: bool) {
	type := left.type if left.kind == .Array else right.type
	if type.is_matrix && left.type != right.type do return
	if type.length > MOST_IN_VECTOR || left.kind == .Array && right.kind == .Array && left.type != right.type do return
	value = zero(type)
	for i in 0..<type.length {
		one := coerce(binary(op, element_or_all(left, i), element_or_all(right, i)) or_return, type.element) or_return
		value.ast = with_element(value.ast, int_const(i64(i)), one.ast)
	}
	return value, true
}

// of a struct or a pointer to one, where it can be anything if the pointer is nil
get_field :: proc(value: Value, position: int) -> Value {
	if value.kind == .Row do return read_bits_of_field(value, position)
	record := value.record
	sort_of(value.type)
	getters := record.pointer_getters if value.kind == .Pointer else record.getters
	arg := value.ast
	field := Value{type = record.fields[position].type}
	make := record.make_pointer if value.kind == .Pointer else record.make if value.kind == .Record else record.makers[position]
	if value.kind == .Union && is_app_of(arg, make) do field.ast = argument(arg, 0)
	else if value.kind != .Union && ast_kind(arg) == .APP_AST && function_of(arg) == make do field.ast = argument(arg, position)
	else do field.ast = apply(getters[position], arg)
	return loaded(field)
}

// For Z3 there are structs with numbers in them that don't fit in an int. Such a struct stands for another one that has an int there,
// always the same one. So everything that reads an int from a struct, an array or a map goes through int!(x), which is x if x fits, and
// something that fits if not. What is stored there always fits.
as_int :: proc(value: Value) -> Value {
	if value.type == type_zahl do return {type = type_int, ast = value.ast, unbounded = true} // only in a struct of the clauses
	if value.type == type_stored_nat do return natural_in(value.ast)
	if !has_numbers(value.type) || value.range != .Int do return value
	value := value
	value.unbounded = false
	if ast_kind(value.ast) == .NUMERAL_AST do return value
	if ast_kind(value.ast) == .APP_AST {
		declaration := function_of(value.ast)
		kind := function_kind(declaration)
		if declaration == encodings.limits[value.type] || kind != z3.OP_DT_ACCESSOR && kind != z3.OP_SELECT do return value
	}
	return to_int(value)
}

// A Nat in something else has a sort of its own, because with an Int there would be lists with a -3 in them. Each number belongs to exactly one
// of them, so two lists with the same numbers are the same one.
declare_stored_nat :: proc() {
	if encodings.limits[type_stored_nat] != nil do return
	sort := sort_of(type_stored_nat)
	decode := function("nat!", {sort}, int_sort)
	encodings.limits[type_stored_nat], verifier.code_of_nat = decode, function("code!", {int_sort}, sort)
	n, a := fresh_constant("n", int_sort), fresh_constant("a", sort)
	code, number := apply(verifier.code_of_nat, n), apply(decode, a)
	is_it := for_all({n}, {pattern(code)}, implies(at_most(int_const(0), n), equal(apply(decode, code), n)))
	is_one := for_all({a}, {pattern(number)}, and(at_most(int_const(0), number), equal(apply(verifier.code_of_nat, number), a)))
	append(&verifier.limited_types, Limited_Type{type_stored_nat, and(is_it, is_one)})
}

natural_in :: proc(a: Term) -> Value {
	declare_stored_nat()
	value := Value{type = type_int, ast = apply(encodings.limits[type_stored_nat], a), unbounded = true}
	if is_app_of(a, verifier.code_of_nat) do if number := (Value{type = type_int, ast = argument(a, 0), unbounded = true}); interval_of(number).low >= 0 do return number
	return with_interval(value, limits_of(type_nat))
}

// What is in a field or an element of this type then
stored :: proc(type: ^Type, value: Value) -> Term {
	if type.kind == .Slice do return kept_slice(value)
	if type != type_stored_nat || value.type == type_stored_nat do return value.ast if type == type_zahl || type == type_stored_nat else stored_int(value).ast
	declare_stored_nat()
	return argument(value.ast, 0) if is_app_of(value.ast, encodings.limits[type_stored_nat]) else apply(verifier.code_of_nat, value.ast)
}

// The same without any of these, as far as it is known which numbers they are. For a model, where code!(-3) can be the one of 0.
without_codes :: proc(a: Term) -> Term {
	Done :: map[Term]Term
	number_of_code :: proc(a: Term, done: ^Done) -> Term {
		if is_app_of(a, verifier.code_of_nat) {
			n := go(argument(a, 0), done)
			return if_then_else(at_most(int_const(0), n), n, int_const(0))
		}
		if is_operation(a, z3.OP_ITE) do return if_then_else(go(argument(a, 0), done), number_of_code(argument(a, 1), done), number_of_code(argument(a, 2), done))
		return apply(encodings.limits[type_stored_nat], go(a, done))
	}
	go :: proc(a: Term, done: ^Done) -> (result: Term) {
		if !is_application(a) || argument_count(a) == 0 do return a
		if known, is_known := done[a]; is_known do return known
		defer done[a] = result
		if function_of(a) == encodings.limits[type_stored_nat] do return number_of_code(argument(a, 0), done)
		if is_operation(a, z3.OP_EQ) && sort_in(argument(a, 0)) == encodings.sorts[type_stored_nat] do return equal(number_of_code(argument(a, 0), done), number_of_code(argument(a, 1), done))
		parts := arguments(a)
		is_changed := false
		for &part in parts {
			before := part
			part = go(part, done)
			is_changed ||= part != before
		}
		return z3.update_term(z3_context, a, u32(len(parts)), raw_data(parts)) if is_changed else a
	}
	done := make(Done, context.temp_allocator)
	return go(a, &done) if encodings.limits[type_stored_nat] != nil else a
}

to_int :: proc(value: Value) -> Value {
	value := value
	if verifier.is_small {
		value.ast = if_then_else(fits_type(value.type, value.ast), value.ast, int_const(0))
		return value
	}
	limit := encodings.limits[value.type]
	if limit == nil {
		name := "length!" if value.type == type_length else "int!" if value.kind == .Int else fmt.tprintf("%s!", text_of_type(value.type))
		limit = function(name, {int_sort}, int_sort)
		encodings.limits[value.type] = limit
		x := fresh_constant("x", int_sort)
		app := apply(limit, x)
		fact := and(fits_type(value.type, app), implies(fits_type(value.type, x), equal(app, x)))
		append(&verifier.limited_types, Limited_Type{value.type, for_all({x}, {pattern(app)}, fact)})
	}
	value.unbounded = false
	value.ast = apply(limit, value.ast)
	return value
}

stored_int :: proc(value: Value) -> Value { return to_int(value) if value.kind == .Int && value.unbounded else value }

// A field that comes from the same field of another one is stored without its int!(...), so a struct that is taken apart and put together
// again is the same one.
make_struct :: proc(type: ^Type, values: []Value) -> Value {
	record := type.record
	if type.kind == .Pointer do declare_pointer(record)
	else do declare_record(record)
	values := slice.clone_to_dynamic(values)
	fields := make([]Term, len(values))
	for value, i in values {
		type := record.fields[i].type if i < len(record.fields) else type_int
		fields[i] = stored(type, value)
		if type == type_zahl || type == type_stored_nat || !has_numbers(value.type) || !is_app_of(fields[i], encodings.limits[value.type]) do continue
		inside := argument(fields[i], 0)
		if record.getters != nil && is_app_of(inside, record.getters[i]) || record.pointer_getters != nil && is_app_of(inside, record.pointer_getters[i]) do fields[i] = inside
	}
	return {type = type, ast = apply(record.make_pointer if type.kind == .Pointer else record.make, ..fields)}
}

is_app_of :: proc(a: Term, declaration: ^z3.Func_Decl) -> bool {
	return declaration != nil && ast_kind(a) == .APP_AST && function_of(a) == declaration
}

fields_of :: proc(value: Value) -> []Value {
	fields := make([]Value, len(value.record.fields))
	for &field, i in fields do field = get_field(value, i)
	return fields
}

// What the compiler says about the target is what it said about this 1prover. The rest is another one in each build, and so nobody knows it.
constant_of_build :: proc(name: string) -> (value: Value, ok: bool) {
	member_of :: proc(name: string, x: $E) -> (Value, bool) {
		if name not_in verifier.enumerations {
			names, numbers := reflect.enum_field_names(E), make([]i64, len(reflect.enum_field_names(E)))
			for number, i in reflect.enum_field_values(E) do numbers[i] = i64(number)
			verifier.enumerations[name] = new_clone(Enumeration{name = name, members = names, numbers = numbers})
		}
		return enum_value(verifier.enumerations[name], fmt.tprint(x))
	}
	switch name {
	case "ODIN_OS":     return member_of("Odin_OS_Type", ODIN_OS)
	case "ODIN_ARCH":   return member_of("Odin_Arch_Type", ODIN_ARCH)
	case "ODIN_ENDIAN": return member_of("Odin_Endian_Type", ODIN_ENDIAN)
	case "ODIN_OS_STRING":   return string_literal(fmt.tprintf("%q", ODIN_OS_STRING))
	case "ODIN_ARCH_STRING": return string_literal(fmt.tprintf("%q", ODIN_ARCH_STRING))
	case "ODIN_DEBUG", "ODIN_TEST", "ODIN_DISABLE_ASSERT", "ODIN_NO_BOUNDS_CHECK", "ODIN_NO_TYPE_ASSERT", "ODIN_NO_RTTI", "ODIN_NO_CRT", "ODIN_NO_ENTRY_POINT", "ODIN_DEFAULT_TO_NIL_ALLOCATOR", "ODIN_DEFAULT_TO_PANIC_ALLOCATOR", "ODIN_VALGRIND_SUPPORT":
		return bool_value(apply(function(fmt.tprintf("%s!", name), {}, bool_sort))), true
	}
	return
}

// name := T{...} at the top of a file can change, unless it is marked with @(rodata) or no code does it.
read_only_value :: proc(name: string) -> ^ast.Expr {
	if variable := verifier.variables[name]; variable != nil do return first_value(variable) if !variable.is_changed else nil
	for statement in verifier.file.decls {
		d := statement.derived_stmt.(^ast.Value_Decl) or_continue
		if !d.is_mutable || d.type != nil || len(d.names) != 1 || len(d.values) != 1 || plain_name(d.names[0]) != name do continue
		for attribute in d.attributes do for entry in attribute.elems do if plain_name(entry) == "rodata" do return d.values[0]
	}
	return nil
}

limit_of_type :: proc(name, type_name: string) -> (value: Value, ok: bool) {
	if name != "min" && name != "max" do return
	type := verifier.type_names[type_name]
	if type == nil do type = basic_type(type_name)
	if type != nil && is_unknown_number(type) {
		low, high := limits_of_unknown(type)
		return {type = type, ast = low if name == "min" else high}, true
	}
	if type != nil && is_float(type) {
		x := largest_float(type.length)
		if name == "min" do x = -x
		if ieee_float(type) do return ieee_constant(float_number(x), type), true
		return float_value(x, type), true
	}
	if type == nil || type.range != .Int || type.kind != .Int && type.kind != .Sized do return
	if type.length == 128 && !type.is_signed && name == "max" do return bits_value(type, z3.mk_bvnot(z3_context, known_bits(type, 0))), true
	limit := limits_of(type).low if name == "min" else limits_of(type).high
	return {type = type, ast = int_to_bits(big_number(limit), type) if is_bits(type) else big_number(limit)}, true
}

is_nil :: proc(value: Value) -> Term {
	sort_of(value.type)
	return false_formula if value.kind == .Union && value.record.has_no_nil else apply(value.record.is_nil, value.ast)
}

zero :: proc(type: ^Type) -> (value: Value) {
	value.type = type
	switch type.kind {
	case .Int:  value.ast = int_const(0) if type != type_stored_nat else stored(type, int_value(int_const(0)))
	case .Real: value.ast = ieee_constant(real_zero(), type).ast if ieee_float(type) else real_zero()
	case .Bool: value.ast = false_formula
	case .String: value, _ = string_literal(`""`)
	case .Array, .Map: value.ast = z3.mk_const_array(z3_context, sort_of(key_of(type)), stored(type.element, zero(type.element)))
	case .Pointer, .Union:
		sort_of(type)
		if type.kind == .Union && type.record.has_no_nil do return to_union(zero(type.record.fields[0].type), type) or_else {}
		value.ast = apply(type.record.make_nil)
	case .Record:
		fields := make([]Value, len(type.record.fields))
		for &field, i in fields do field = zero(type.record.fields[i].type)
		return make_struct(type, fields)
	case .Enum:
		zero, has_zero := slice.linear_search(type.enumeration.numbers, 0)
		if has_zero do value, _ = enum_value(type.enumeration, type.enumeration.members[zero])
		else do value.ast = fresh_constant("no_member", sort_of(type))
	case .Sized, .Bit_Set, .Row: value.ast = known_bits(type, 0)
	case .Unknown:
		if type.unknown.is_integer do return {type = type, ast = int_const(0)}
		if type.unknown.zero == nil do type.unknown.zero = fresh_constant("zero", sort_of(type))
		value.ast = type.unknown.zero
	case .Slice:
		value.len, value.memory = int_const(0), int_const(0)
		value.ast = z3.mk_const_array(z3_context, int_sort, stored(type.element, zero(type.element)))
	case .Procedure: value.ast = int_const(0)
	case .Type: value.ast = true_formula
	case .Nil, .Member, .Literal: panic("there is no zero value of this type")
	}
	return
}

enum_value :: proc(enumeration: ^Enumeration, member: string) -> (value: Value, ok: bool) {
	declare_enum(enumeration)
	if i, ok := enumeration.aliases[member]; ok do return {type = type_of_enum(enumeration), ast = apply(enumeration.values[i])}, true
	for name, i in enumeration.members do if name == member {
		return {type = type_of_enum(enumeration), ast = apply(enumeration.values[i])}, true
	}
	return
}

number_of_member :: proc(value: Value) -> (number: Value) {
	declare_enum(value.enumeration)
	numbers := value.enumeration.numbers
	number = int_value(int_const(numbers[0]))
	for n, i in numbers do number.ast = if_then_else(equal(value.ast, apply(value.enumeration.values[i])), int_const(n), number.ast)
	return with_interval(number, {i128(slice.min(numbers)), i128(slice.max(numbers))})
}

// The one with this number, and when there is one
member_with_number :: proc(enumeration: ^Enumeration, n: Term) -> (value: Value, is_there: Term) {
	declare_enum(enumeration)
	value, is_there = {type = type_of_enum(enumeration), ast = apply(enumeration.values[0])}, false_formula
	for number, i in enumeration.numbers {
		is_it := equal(n, int_const(number))
		value.ast, is_there = if_then_else(is_it, apply(enumeration.values[i]), value.ast), or(is_there, is_it)
	}
	return
}

// An unknown value. What is known because of its type is added to the state.
fresh :: proc(state: ^State, name: string, type: ^Type, length: Term = nil) -> (value: Value) {
	verifier.cannot_define = true
	if type.kind == .Type do return {type = type, ast = true_formula, special = verifier.type_names[name]}
	prefix := name
	value = variable_value(type, fresh_constant(prefix, sort_of(type)))
	if type.kind == .Slice do value.len = length if length != nil else fresh_length(prefix)
	if type.kind == .Int && type.range == .Nat do with_interval(value, limits_of(type))
	assume(state, is_valid(type, value))
	if type.kind == .Record do assume(state, fields_fit(type, value.ast))
	if has_inner_slices(type) do note_newest(state, value)
	return
}

fresh_real :: proc(state: ^State, name: string, type: ^Type, length: Term = nil) -> (value: Value) {
	value = fresh(state, name, type, length)
	if type.kind == .Pointer do append(&verifier.real_pointers, value)
	return
}

// Two structs are equal if all of their fields are, so there may be nothing in them that isn't possible in Odin.
fields_fit :: proc(type: ^Type, a: Term) -> Term {
	all := true_formula
	sort_of(type)
	for field, i in type.record.fields {
		one := apply(type.record.getters[i], a)
		all = and(all, fields_fit(field.type, one) if field.type.kind == .Record else fits_type(field.type, one))
	}
	return all
}

fits_type :: proc(type: ^Type, a: Term) -> Term {
	if is_unknown_number(type) {
		low, high := limits_of_unknown(type)
		return and(at_most(low, a), at_most(a, high))
	}
	return is_between(a, limits_of(type)) if has_numbers(type) && sort_in(a) == int_sort else true_formula
}

// Of a T that is an integer. The smallest one has 8 bits, and without a sign it begins at 0.
limits_of_unknown :: proc(type: ^Type) -> (low, high: Term) {
	unknown := type.unknown
	if unknown.low == nil {
		unknown.low, unknown.high = fresh_constant(fmt.tprintf("min(%s)", unknown.name), int_sort), fresh_constant(fmt.tprintf("max(%s)", unknown.name), int_sort)
		has_sign := equal(unknown.low, sub(int_const(-1), unknown.high))
		append(&verifier.limited_types, Limited_Type{type, and(at_most(int_const(127), unknown.high), or(equal(unknown.low, int_const(0)), has_sign))})
	}
	return unknown.low, unknown.high
}

// Everything that is known about a value because of its type. That one can be a Nat or a Zahl, unlike value.type.
is_valid :: proc(type: ^Type, value: Value) -> Term {
	if type.kind != .Slice do return and(fits_type(type, value.ast), type_invariant(value))
	if verifier.is_small {
		all := is_length(value.len)
		for i in i64(-1)..=SMALL_LENGTH {
			element := element_at(value.ast, int_const(i))
			all = and(all, is_small_or_large(element) if type.element.kind == .Int else fits_type(type.element, element))
		}
		return all
	}
	if elements := (Elements{value.ast, type.element}); elements not_in verifier.elements_fit { // the same words for the same thing are easier for Z3 too
		k := fresh_constant("k", int_sort)
		fits := for_all({k}, {}, fits_type(type.element, element_at(value.ast, k)))
		verifier.elements_fit[elements] = fits
		if has_numbers(type.element) do verifier.says_elements_fit[simplified(fits)] = elements
	}
	return and(is_length(value.len), verifier.elements_fit[Elements{value.ast, type.element}])
}

to_zahl :: proc(value: Value) -> Value {
	if value.kind != .Sized && !is_unknown_number(value.type) do return {type = value.type, ast = value.ast, unbounded = true}
	return {type = type_int, ast = bits_to_int(value.ast, value.is_signed) if is_bits(value.type) else value.ast, unbounded = true}
}

same_or_not :: proc(op: tokenizer.Token_Kind, same: Term) -> (value: Value, ok: bool) {
	return bool_value(same if op == .Cmp_Eq else not(same)), op == .Cmp_Eq || op == .Not_Eq
}

MOST_BITS :: 1 << 16

// A dynamic shift with an untyped left operand takes its width from the
// enclosing expression. Keep the operands as well as the default int result:
// widening that result afterwards has already lost the high bits.
Pending_Word :: struct {
	op: tokenizer.Token_Kind,
	left, right: Value,
}

word_at_width :: proc(word: ^Pending_Word, type: ^Type) -> (value: Value, ok: bool) {
	left := convert_number(word.left, type) or_return
	right := word.right
	if word.op != .Shl && word.op != .Shr do right = convert_number(right, type) or_return
	return binary_with_types(word.op, left, right)
}

binary :: proc(op: tokenizer.Token_Kind, left, right: Value) -> (value: Value, ok: bool) {
	right, is_untyped := right, left.is_untyped && right.is_untyped
	if op == .Shl || op == .Shr {
		if distance := to_zahl(right); is_number(distance.ast) do right = distance // like uint(3)
		is_untyped = left.is_untyped
	}
	_, pending_left := left.special.(^Pending_Word)
	_, pending_right := right.special.(^Pending_Word)
	if is_untyped && !pending_left && !pending_right do if known := known_result(op, left.ast, right.ast); known != nil do return untyped(known), true
	value, ok = binary_with_types(op, left, right)
	#partial switch op {
	case .Add, .Sub, .Mul, .Shl, .Shr, .And, .Or, .Xor, .And_Not:
		value.is_untyped = is_untyped
		if ok && is_untyped && (op == .Shl || op == .Shr || pending_left || pending_right) do value.special = new_clone(Pending_Word{op, left, right})
	}
	return
}

// 1 + x has the type of x, like x + 1. In a clause an exact number stays exact next to one of a type with limits.
with_same_type :: proc(left, right: Value) -> (Value, Value) {
	left, right := left, right
	has_own_width :: proc(type: ^Type) -> bool { return type.kind == .Sized || is_unknown_number(type) }
	if left.kind == .Int && left.unbounded && has_own_width(right.type) do right = to_zahl(right)
	if right.kind == .Int && right.unbounded && has_own_width(left.type) do left = to_zahl(left)
	if without_type(left) || has_own_width(right.type) || right.kind == .Bit_Set do left, _ = coerce(left, right.type)
	if without_type(right) || has_own_width(left.type) || left.kind == .Bit_Set do right, _ = coerce(right, left.type)
	return left, right
}

binary_with_types :: proc(op: tokenizer.Token_Kind, left, right: Value) -> (value: Value, ok: bool) {
	left, right := left, right
	if is_map(right) && right.kind == .Record && (op == .In || op == .Not_In) {
		key := as_key(left, right.type) or_return
		return bool_value(is_key(right, key) if op == .In else not(is_key(right, key))), true
	}
	if is_cstring(right) && left.kind == .String do left, right = right, left
	if is_cstring(left) && right.kind == .String {
		// For x == "" Odin asks for the length, and nil has none. Two variables are only the same if none or both are nil.
		if right.ast == zero(type_string).ast do return same_or_not(op, equal_strings(text_in(left), right))
		right = coerce(right, left.type) or_return
	}
	if left.kind == .Nil && (right.kind == .Pointer || right.kind == .Union) do left, right = right, left
	if (left.kind == .Pointer || left.kind == .Union) && right.kind == .Nil do if value, ok = same_or_not(op, is_nil(left)); ok do return
	if left.kind == .Nil && right.kind == .Procedure do left, right = right, left
	if left.kind == .Procedure && right.kind == .Nil do return same_or_not(op, not(is_a_procedure(left)))
	if left.kind == .Procedure && left.type == right.type do return same_or_not(op, equal(left.ast, right.ast))
	if is_map(left) && right.kind == .Nil && left.kind == .Record || is_map(right) && left.kind == .Nil {
		whole := left if is_map(left) else right
		if whole.ast == zero(whole.type).ast do return same_or_not(op, true_formula)
		is_nil := fresh_constant("nil", bool_sort) // after a delete_key the memory is still there
		return same_or_not(op, and(is_nil, has_no_keys(whole)))
	}
	if is_map(left) || is_map(right) do return
	if left.kind == .Nil && right.kind == .Enum do left, right = right, left
	if left.kind == .Enum && right.kind == .Nil && slice.contains(left.enumeration.numbers, 0) do return same_or_not(op, equal(left.ast, zero(left.type).ast))
	if left.kind == .Union && right.kind != .Nil do right, _ = coerce(right, left.type)
	if right.kind == .Union && left.kind != .Nil do left, _ = coerce(left, right.type)
	if left.kind == .Member do left, _ = coerce(left, right.type)
	if right.kind == .Member do right, _ = coerce(right, left.type)
	if op == .Shl || op == .Shr {
		if left.kind == .Int && right.kind == .Int do if known := known_result(op, left.ast, right.ast); known != nil {
			if left.unbounded || is_known_inside(known, limits_inside(left.type)) do return {type = left.type, ast = known, unbounded = left.unbounded}, true
		}
		if _, bits, are_known := both_known(int_const(0), right.ast); left.kind == .Int && right.kind == .Int && are_known && bits >= 0 && bits <= MOST_BITS {
			power := z3.mk_numeral(z3_context, fmt.ctprint(doubled(1, int(bits))), int_sort)
			if op == .Shr {
				quotient := Value{type = left.type, ast = z3.mk_div(z3_context, left.ast, power), unbounded = left.unbounded}
				if left.unbounded do return quotient, true
				// A shift can leave the old interval. Division by a positive power of two preserves the order of its endpoints.
				bounds := interval_of(left)
				shift := uint(min(bits, 63))
				return with_interval(quotient, {bounds.low >> shift, bounds.high >> shift}), true
			}
			product := multiply(left.ast, power)
			if left.unbounded do return {type = left.type, ast = simplified(product), unbounded = true}, true
			if bits >= 64 do return int_value(int_const(0)), true
			return fitted(left.type, product, product_of(interval_of(left), {1 << uint(bits), 1 << uint(bits)})), true
		}
		return shifted(op, left, right)
	}
	if op == .In || op == .Not_In {
		value = is_member_of(left, right) or_return
		if op == .Not_In do value.ast = not(value.ast)
		return value, true
	}
	// In uint(i) < len(a), the length always fits in uint. Preserve
	// the conversion of i, so negative indices compare as large words.
	if op == .Lt && left.kind == .Sized && left.length == 64 && !left.is_signed && right.type == type_int && !right.unbounded && interval_of(right).low >= 0 {
		right = convert_number(right, left.type) or_return
	}
	// An untyped mask can exceed max(int) and still fit the other word.
	// Resolve its width before with_same_type promotes an exact operand.
	if op == .And || op == .Or || op == .Xor || op == .And_Not {
		if left.kind == .Sized && right.kind == .Int && right.is_untyped && right.unbounded do right = known_number_as(right, left.type) or_return
		if right.kind == .Sized && left.kind == .Int && left.is_untyped && left.unbounded do left = known_number_as(left, right.type) or_return
	}
	if op == .Mul && (is_matrix(left) || is_matrix(right)) do return matrix_product(left, right)
	if left.kind == .Array && right.kind == .Literal do right = coerce(right, left.type) or_return
	if right.kind == .Array && left.kind == .Literal do left = coerce(left, right.type) or_return
	if (left.kind == .Array || right.kind == .Array) && (op == .Add || op == .Sub || op == .Mul || op == .Quo && is_float(left.type.element if left.kind == .Array else right.type.element)) do return for_each_element(op, left, right)
	if is_complex(left.type) || is_complex(right.type) do return calculate_complex(op, left, right)
	left, right = with_same_type(left, right)
	if left.kind == .Real || right.kind == .Real do return calculate_reals(op, left, right)
	if left.kind != right.kind do return
	if left.kind == .Sized || left.kind == .Bit_Set {
		if left.type != right.type do return
		if is_bits(left.type) do return binary_bits(op, left, right)
		return calculate(op, left, right)
	}
	if left.kind == .Int && (op == .And || op == .Or || op == .Xor || op == .And_Not) {
		if known := known_result(op, left.ast, right.ast); known != nil do return {type = left.type, ast = known, unbounded = left.unbounded || right.unbounded}, true
		return bits_of_numbers(op, left, right)
	}
	if left.kind == .Int do return calculate(op, left, right)
	if left.kind == .Slice && (op == .Cmp_Eq || op == .Not_Eq) && left.type.element == right.type.element do return same_or_not(op, equal_slices(left, right) or_return)
	l, r := left.ast, right.ast
	switch left.kind {
	case .Array:
		if left.type != right.type || op != .Cmp_Eq && op != .Not_Eq || left.length > 32 do return
		same := true_formula
		for i in 0..<left.length {
			x, y := left, right
			index := int_const(i64(i))
			x.type, x.ast, y.type, y.ast = left.element, element_at(l, index), left.element, element_at(r, index)
			both := binary(.Cmp_Eq, as_int(x), as_int(y)) or_return
			same = and(same, both.ast)
		}
		return same_or_not(op, same)
	case .Slice, .Nil, .Member, .Literal, .Sized, .Bit_Set, .Procedure, .Real, .Type:
	case .String:
		if op == .Add do return concat(left, right), true
		return same_or_not(op, equal_strings(left, right))
	case .Enum:
		if left.type != right.type do return
		if op == .Cmp_Eq || op == .Not_Eq do return same_or_not(op, equal(l, r))
		if op == .Lt || op == .Lt_Eq || op == .Gt || op == .Gt_Eq do return calculate(op, number_of_member(left), number_of_member(right))
	case .Record, .Pointer, .Union, .Row, .Map, .Unknown:
		if left.type != right.type do return
		if is_unknown_number(left.type) do return calculate(op, left, right)
		has_slices := left.kind == .Record && !is_map(left) && has_inside(left.type, {.Slice})
		if has_array(left.type) || has_slices {
			// A Z3 array is total, including indices outside the Odin
			// array. Compare each field using its own equality instead. Two slices are the same if their elements are, in whatever memory.
			if left.kind != .Record || len(left.record.heap_fields) > 0 || has_array(left.type) && has_inside(left.type, {.Pointer, .Map, .Union, .Unknown}) do return
			if op != .Cmp_Eq && op != .Not_Eq || verifier.is_ieee && has_floats(left.type) do return
			same := true_formula
			for _, i in left.record.fields {
				both := binary(.Cmp_Eq, get_field(left, i), get_field(right, i)) or_return
				same = and(same, both.ast)
			}
			return same_or_not(op, same)
		}
		if has_floats(left.type) { // a Real is a number, and its equality is the one of Z3
			if verifier.is_ieee do return // structural equality is not FP equality
			note_floats()
		}
		return same_or_not(op, equal(l, r))
	case .Bool:
		if op == .Cmp_And || op == .And do return bool_value(and(l, r)), true
		if op == .Cmp_Or || op == .Or do return bool_value(or(l, r)), true
		return same_or_not(op, equal(l, r))
	case .Int:
	}
	return
}

// Only for clauses, Odin can't compare slices: they are the same if they are as long and have the same in them.
equal_slices :: proc(left, right: Value) -> (same: Term, ok: bool) {
	same = equal(left.len, right.len)
	if length, is_known := known_number(right.len); is_known {
		for i in 0..<length do same = and(same, (binary(.Cmp_Eq, element_of(left, int_const(i)), element_of(right, int_const(i))) or_return).ast)
		return same, true
	}
	k := fresh_constant("k", int_sort)
	both := binary(.Cmp_Eq, element_of(left, k), element_of(right, k)) or_return
	patterns: [dynamic]^z3.Pattern
	for slice in ([2]Value{left, right}) do if read := element_at(slice.ast, k); allowed_in_pattern(read) do append(&patterns, pattern(read))
	return and(same, for_all({k}, patterns[:], implies(and(at_most(int_const(0), k), less(k, left.len)), both.ast))), true
}

choose :: proc(condition, x, y: Value) -> (value: Value, ok: bool) {
	is_untyped := x.is_untyped && y.is_untyped
	x, y := x, y
	if condition.kind == .Bool && x.kind == .Member && y.kind == .Member do return {type = x.type, special = new_clone(Choice{condition.ast, x, y})}, true
	if without_type(x) do x, _ = coerce(x, y.type)
	if x.kind == .Real || y.kind == .Real do x, y = same_reals(x, y) or_return
	converted, matches := coerce(y, x.type)
	if matches do y = converted
	else if converted, matches = coerce(x, y.type); matches do x = converted // 5 if ... else a Maybe(int)
	if condition.kind != .Bool || x.type != y.type || without_type(x) || x.kind == .Slice do return
	if condition.ast == true_formula do return x, true
	if condition.ast == false_formula do return y, true
	value = {type = x.type, ast = if_then_else(condition.ast, x.ast, y.ast), unbounded = x.unbounded || y.unbounded, is_untyped = is_untyped}
	if has_numbers(value.type) do value = with_interval(value, union_of(interval_of(x), interval_of(y)))
	return value, true
}

