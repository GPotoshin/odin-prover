package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"
import "z3"

/*
Thats the type system for the prover language. New types are registerted, form a tree and compared.
We are referencing to the same type by a pointer and system guarantees to reference to the same entry
*/

// gp: yee, sharing memory is hard. I should work on types.
Kind :: enum {
	Int, // an unbounded integer for Z3, wrap() makes it overflow the same way as in Odin
	Real, // gp: ok
	Bool, // gp: ok
	String, // compared by what is in it
	Sized, // u8 to u128, i8 to i128 and rune. Use bits when their representation matters.
	Bit_Set,
	Array, // gp: ok
	Slice, // only a parameter or a new one from make, so that it is known which of them share memory
	Record,
	// A pointer to a struct that never changes, so it is the same as the struct itself or nil, and can't be a part of itself.
	Pointer,
	Union,
	Row, // the bits of a #raw_union or a bit_field, see bytes_of_values.odin
	Enum,
	Map, // from every integer to a value, only in clauses
	Unknown, // a type that is only declared in clauses or as $T, with at least one value
	Procedure,
	Type, // itself, for $T: typeid
	Nil, // that isn't converted to the type of a pointer yet
	Member, // of an enum, where it isn't known yet of which one
	Literal,
}

// There is only one of each, so two types are the same if the pointers are. See unique_type().
Type :: struct {
	kind: Kind,
	range: Range,
	element: ^Type, // .Slice, .Array, .Map, .Procedure: what it returns
	key: ^Type, // .Map, if it isn't an int
	// What a procedure takes, in the arena from its end, see arena.odin. Out of line so that the types stay one array, and
	// nothing in it ever changes. Two of them are the same when what is in them is, which is same_type() says, because '=='
	// is not defined for a slice.
	params: []^Type,
	length: int, // .Array: the elements, .Sized, .Bit_Set, .Row, .Real: the bits, .Procedure: the parameters
	lowest: int, // .Bit_Set, .Array: the number that belongs to the first bit or element
	record: ^Record,
	enumeration: ^Enumeration, // .Enum, and .Bit_Set and .Array if the members of one are in it or lead to the elements
	unknown: ^Unknown_Type,
	is_dynamic, is_signed, is_matrix: bool,
	never_returns: bool, // .Procedure: -> !
}

// Compare the parameter types by contents. Solver handles live in Type_Encodings.
same_type :: proc(a, b: Type) -> bool {
	if a.kind != b.kind || a.range != b.range || a.element != b.element || a.key != b.key || a.length != b.length || a.lowest != b.lowest ||
	   a.record != b.record || a.enumeration != b.enumeration || a.unknown != b.unknown || a.is_dynamic != b.is_dynamic ||
	   a.is_signed != b.is_signed || a.is_matrix != b.is_matrix || a.never_returns != b.never_returns {
		return false
	}
	return slice.equal(a.params, b.params)
}

// The one type for what is given: there is only one of each, so two types are the same if the pointers are. What it is made of
// goes into the arena of the types, which is a contiguous array of them and never gives anything back during a run, see arena.odin.
unique_type :: proc(type: Type) -> ^Type {
	type := type
	for &other in types_in_arena() do if same_type(other, type) do return &other
	if len(type.params) > 0 {
		// The parameters of a procedure type are few, and they stay out of the arena so that the types keep being one array.
		parameters := make([]^Type, len(type.params), permanent_allocator)
		copy(parameters, type.params)
		type.params = parameters
	}
	return add_type_to_arena(type)
}

type_int, type_nat, type_stored_nat, type_zahl, type_length, type_bool, type_string, type_nil, type_member, type_literal, type_typeid: ^Type

start_types :: proc() {
	type_int = unique_type({kind = .Int})
	type_nat = unique_type({kind = .Int, range = .Nat})
	type_stored_nat = unique_type({kind = .Int, range = .Stored_Nat})
	type_length = unique_type({kind = .Int, range = .Length})
	type_zahl = unique_type({kind = .Int, range = .Zahl})
	type_bool = unique_type({kind = .Bool})
	type_string = unique_type({kind = .String})
	type_nil = unique_type({kind = .Nil})
	type_real = unique_type({kind = .Real})
	type_f16 = unique_type({kind = .Real, length = 16})
	type_f32 = unique_type({kind = .Real, length = 32})
	type_f64 = unique_type({kind = .Real, length = 64})
	type_written = unique_type({kind = .Real, length = WRITTEN})
	type_member = unique_type({kind = .Member})
	type_literal = unique_type({kind = .Literal})
	type_typeid = unique_type({kind = .Type})
}

type_of_record :: proc(record: ^Record) -> ^Type {
	if len(record.places) > 0 do return unique_type({kind = .Row, record = record, length = record.length})
	return unique_type({kind = .Union if record.is_union else .Record, record = record})
}
// What N is in the type [N]int. It is among the types that the names of a generic pred stand for.
type_of_number :: proc(n: int) -> ^Type { return unique_type({kind = .Type, lowest = n, is_signed = true}) }
number_of_type :: proc(type: ^Type) -> (n: int, is_one: bool) { return type.lowest if type != nil else 0, type != nil && type.kind == .Type && type.is_signed }

type_of_pointer :: proc(record: ^Record) -> ^Type { return unique_type({kind = .Pointer, record = holder_of(type_of_record(record)) if record.is_union || len(record.places) > 0 else record}) }
pointer_type :: proc(type: ^Type) -> ^Type { return type_of_pointer(type.record) if type.kind == .Record else unique_type({kind = .Pointer, record = holder_of(type)}) }
type_of_enum :: proc(enumeration: ^Enumeration) -> ^Type { return unique_type({kind = .Enum, enumeration = enumeration}) }

// gp: seemsed alright
type_of_sized :: proc(bits: int, is_signed := false) -> ^Type {
	return unique_type({kind = .Sized, length = bits, is_signed = is_signed})
}

Basic :: enum { None, Int, Bool, String, CString, Complex, U8, U16, U32, U64, U128, I8, I16, I32, I64, I128, F16, F32, F64 }

// gp: if it is used for parsing seems alright
// Recognizing a name requires neither a type table nor a solver context.
basic_name :: proc(name: string) -> Basic {
	switch name {
	case "int":          return .Int
	case "bool":         return .Bool
	case "string":       return .String
	case "cstring":      return .CString
	case "complex32", "complex64", "complex128": return .Complex
	case "u8", "byte":   return .U8
	case "u16":          return .U16
	case "u32":          return .U32
	case "u64", "uint":  return .U64
	case "uintptr":     return .U64 if size_of(uintptr) == 8 else .U32
	case "u128":         return .U128
	case "i8":           return .I8
	case "i16":          return .I16
	case "i32", "rune":  return .I32 // gp: rune is signed 32 bit integer representing a Unicode code point and a distinct type to `i32`
	case "i64":          return .I64
	case "i128":         return .I128
	case "f16":          return .F16
	case "f32":          return .F32
	case "f64":          return .F64
	}
	return .None
}

basic_type :: proc(name: string) -> ^Type {
	switch basic_name(name) {
	case .None:   return nil
	case .Int:    return type_int
	case .Bool:   return type_bool
	case .String: return type_string
	case .CString: return cstring_type()
	case .Complex: return complex_type(name)
	case .U8:     return type_of_sized(8)
	case .U16:    return type_of_sized(16)
	case .U32:    return type_of_sized(32)
	case .U64:    return type_of_sized(64)
	case .U128:   return type_of_sized(128)
	case .I8:     return type_of_sized(8, true)
	case .I16:    return type_of_sized(16, true)
	case .I32:    return type_of_sized(32, true)
	case .I64:    return type_of_sized(64, true)
	case .I128:   return type_of_sized(128, true)
	case .F16:    return type_f16
	case .F32:    return type_f32
	case .F64:    return type_f64
	}
	unreachable()
}

// nil or a text. It has no byte that is 0, and only a literal can become one without a call.
CSTRING :: "cstring"
cstring_type :: proc() -> ^Type {
	record := verifier.records[CSTRING]
	if record == nil {
		record = new_clone(Record{name = CSTRING, declared_name = CSTRING, is_union = true, complete = true, fields = slice.clone([]Param{{"string", type_string}})})
		verifier.records[CSTRING] = record
		append(&verifier.records_in_order, record)
	}
	return type_of_record(record)
}
is_cstring :: proc(value: Value) -> bool { return value.type != nil && value.kind == .Union && value.record.name == CSTRING }

// string(c), and what has a length
text_in :: proc(value: Value) -> Value {
	if !is_cstring(value) do return value
	return {type = type_string, ast = if_then_else(has_variant(value, 0), get_field(value, 0).ast, zero(type_string).ast)}
}

// Interval uses the two ends of i128 as infinities. Its arithmetic cannot
// represent the period 2^128, so use an exact bit vector even on the first try.
is_bits :: proc(type: ^Type) -> bool { return type.kind == .Bit_Set || type.kind == .Sized && (verifier.has_bits || type.length == 128) }
has_numbers :: proc(type: ^Type) -> bool { return type.kind == .Int || type.kind == .Sized && !is_bits(type) || is_unknown_number(type) }

// $T with 'where intrinsics.type_is_integer(T)': a number between min(T) and max(T), and nobody knows how large these are.
is_unknown_number :: proc(type: ^Type) -> bool { return type.kind == .Unknown && type.unknown.is_integer }

is_integer_type :: proc(type: ^Type) -> bool { return type.kind == .Int || type.kind == .Sized || is_unknown_number(type) }

Range :: enum {
	Int, // Odins int, i.e. 64
	Nat, // >= 0
	Zahl, // all
	Stored_Nat,
	Length, // of a slice in something else
}

Enumeration :: struct {
	name: string,
	members: []string,
	aliases: map[string]int, // alternate spellings of existing members
	numbers: []i64, // 0, 1, 2, ... if the code doesn't say something else
	sort: ^z3.Sort,
	values: []^z3.Func_Decl,
}

Unknown_Type :: struct {
	name: string,
	sort: ^z3.Sort,
	some, zero: Term,
	is_marked: ^z3.Func_Decl,
	is_integer: bool,
	is_opaque: bool, // nobody knows what this type is
	low, high: Term, // of an integer: min(T) and max(T)
}

Known_Types :: struct {
	records: map[string]^Record,
	records_in_order: [dynamic]^Record, // a map has another order every time, and Z3 isn't always as fast then
	enumerations: map[string]^Enumeration,
	declared: Declarations,
	unknown_types: map[string]^Unknown_Type,
	marked_sorts: map[^z3.Sort]^Unknown_Type,
	limited_types: [dynamic]Limited_Type,
	code_of_nat: ^z3.Func_Decl,
	parts: [dynamic]Part_Functions,
	facts_about_parts: [dynamic]Term,
	parts_known: [2]int,
	key_functions: [dynamic]Key_Functions,
	map_sums: [dynamic]Map_Sum,
	facts_about_keys: [dynamic]Term,
	values: [dynamic]Known_Procedure, // the ones that are used as a value, see procedure_values.odin
	called_types: [dynamic]^Type,
	pure: [dynamic]Term, // the unknown ones that a clause calls
	asks_if_pure: bool,
	says_elements_fit: map[Term]Elements,
	elements_fit: map[Elements]Term, // and the other way round
	ghost_types: []^Type,
	heap_columns: [dynamic]Heap_Column,
	reading: int,
	is_about_a_call: bool, // a struct can have a procedure that is about the same struct
}

Elements :: struct {
	array: Term,
	type: ^Type,
}

Record :: struct {
	name, declared_name: string,
	type_names: map[string]^Type,
	arguments: []^Type,
	fields: []Param,
	heap_fields: []Param,
	promotions: map[string]int, // owning field for a using selector in a read-only view
	complete, is_checked: bool,
	unsupported_field: string,
	unsupported_why: string, // what is wrong with that field, so that a message can name the real cause
	failed, is_heap: bool,
	sort: ^z3.Sort,
	make: ^z3.Func_Decl,
	getters: []^z3.Func_Decl,
	pointer_sort: ^z3.Sort,
	make_nil, is_nil, make_pointer: ^z3.Func_Decl,
	pointer_getters: []^z3.Func_Decl,
	is_union, is_map, is_complex: bool,
	places: []Bits_Of_Field, // if it is a .Row: which ones belong to each of the fields
	length: int, // and how many there are
	has_no_nil: bool, // union #no_nil {...}
	has_results: bool, // the results of a procedure
	makers, testers: []^z3.Func_Decl,
	is_holder: bool, // of what a pointer points to, if that isn't a struct
	depth: ^z3.Func_Decl,
}

Param :: struct {
	name: string,
	type: ^Type,
}

read_type :: proc(type: ^ast.Expr, pos: tokenizer.Pos) -> (result: ^Type, ok: bool) {
	if type != nil {
		#partial switch t in type.derived_expr {
		case ^ast.Ident:
			if t.pos.file == IN_CLAUSE do if number := number_in_clause(t.name); number != nil do return in_another(number), true
			if known := type_named(t.name); known != nil && !(known.kind == .Record && len(known.record.heap_fields) > 0) && (known.record == nil || known.kind == .Pointer || known.record.complete || (known.record.is_union || t.pos.file == IN_CLAUSE || verifier.is_about_a_call) && verifier.reading > 0) do return known, true
		case ^ast.Distinct_Type: return read_type(t.type, pos)
		case ^ast.Ellipsis: if t.expr != nil do return unique_type({kind = .Slice, element = read_element(t.expr, pos) or_return}), true
		case ^ast.Typeid_Type: return type_typeid, true
		case ^ast.Poly_Type:
			known := verifier.type_names[t.type.name]
			if t.specialization != nil {
				special := read_type(t.specialization, pos) or_return
				if known != nil && known != special do break
				known = special
			} else if known == nil do known = unknown_type(t.type.name)
			verifier.type_names[t.type.name] = known
			return known, true
		case ^ast.Dynamic_Array_Type:
			if t.tag != nil do break
			element := read_element(t.elem, pos) or_return
			return unique_type({kind = .Slice, element = element, is_dynamic = true}), true
		case ^ast.Proc_Type: if made := read_procedure_type(t); made != nil do return made, true
		case ^ast.Pointer_Type:
			if t.tag != nil do break
			if whole, is_whole := t.elem.derived_expr.(^ast.Map_Type); is_whole do return type_of_pointer((read_type(whole, pos) or_return).record), true
			if record := record_in_code(t.elem); record != nil && (record.complete || verifier.reading > 0) do return type_of_pointer(record), true
			if name := plain_name(t.elem); name != "" && verifier.records[name] != nil do break // there is something in it that says more
			if element := read_type(t.elem, pos) or_return; element.kind != .Slice && element.kind != .Procedure do return pointer_type(element), true
		case ^ast.Call_Expr:
			if record := record_in_code(t); record != nil && (record.complete || record.is_union && verifier.reading > 0) do return type_of_record(record), true
		case ^ast.Array_Type:
			if t.tag != nil do break
			element := read_element(t.elem, pos) or_return
			if t.len == nil do return unique_type({kind = .Slice, element = element}), true
			if keys := read_enum(plain_name(t.len)); keys != nil do return array_by(keys, element), true
			length := known_number(constant(t.len).ast) or_break
			return unique_type({kind = .Array, element = element, length = int(length)}), true
		case ^ast.Matrix_Type: if type, known := matrix_type(t, pos); known do return type, true
		case ^ast.Map_Type:
			if t.pos.file != IN_CLAUSE {
				if whole := read_map_type(t); whole != nil do return whole, true
				return {}, unsupported(pos, "'%s' (a map in an array or in another map, or with keys that have a pointer, a slice, an array or a float in them)", code_of(t))
			}
			if plain_name(t.key) != "int" do break
			element := read_element(t.value, pos) or_return
			return unique_type({kind = .Map, element = element}), true
		case ^ast.Enum_Type: // without a name, like the one in 'kind: enum { A, B }'
			name := fmt.tprintf("enum{{%d}}", t.pos.offset)
			enumeration := verifier.enumerations[name]
			if enumeration == nil do enumeration = declare_members(name, t)
			if enumeration != nil do return type_of_enum(enumeration), true
		case ^ast.Bit_Set_Type: if set := read_bit_set(t); set != nil do return set, true
		case ^ast.Union_Type, ^ast.Struct_Type, ^ast.Bit_Field_Type: if record := read_record(name_without_a_name(type), nil, type); record != nil && record.complete do return type_of_record(record), true
		}
	}
	inside := type
	if pointer, is_pointer := (type.derived_expr if type != nil else nil).(^ast.Pointer_Type); is_pointer do inside = pointer.elem
	if record := verifier.records[plain_name(inside)] if inside != nil else nil; record != nil && record.unsupported_field != "" {
		// A complete sentence, because the reason is a sentence of its own: unsupported() would end it with "isn't supported".
		if record.unsupported_why != "" do return {}, not_verified(pos.line, "a clause can't use '%s', because the type of its field '%s' can't be in a struct: %s", code_of(inside), record.unsupported_field, record.unsupported_why)
		return {}, unsupported(pos, "'%s', because its field '%s' is of a type that a clause can't hold, and only numbers, enums, pointers, strings and slices of those can be in one,", code_of(inside), record.unsupported_field)
	}
	return {}, unsupported(pos, "%s", what_it_is(type))
}

// Two of them are the same type if they are written the same, so the text is the name.
name_without_a_name :: proc(type: ^ast.Expr) -> string {
	b := strings.builder_make()
	text := code_of(type)
	for i in 0..<len(text) {
		last := b.buf[len(b.buf)-1] if len(b.buf) > 0 else 0
		if !strings.is_space(rune(text[i])) do strings.write_byte(&b, text[i])
		else if is_part_of_name(last) && is_part_of_name(strings.trim_left_space(text[i:])[0]) do strings.write_byte(&b, ' ')
	}
	for ident in find_all(type, ^ast.Ident) do if known := verifier.type_names[ident.name]; known != nil do fmt.sbprintf(&b, " with %s as %d", ident.name, number_of(known))
	return strings.to_string(b)
}

size_of_type :: proc(type: ^Type) -> i64 {
	#partial switch type.kind {
	case .Int:         return 8
	case .Bool:        return 1
	case .String:      return 16
	case .Sized, .Real: return i64(type.length) / 8
	}
	return 0
}

// Bytes, as far as they follow from the declaration. Everything lies at a multiple of its alignment, as in C.
static_size :: proc(expr: ^ast.Expr) -> i64 { size, _ := layout_of(expr); return size }

layout_of :: proc(expr: ^ast.Expr, depth := 0) -> (size, align: i64) {
	WORD :: size_of(int)
	if expr == nil || depth > 16 do return
	#partial switch t in strip_parens(expr).derived_expr {
	case ^ast.Ident:
		if depth == 0 && verifier.theorem != nil && verifier.theorem.lit != nil && is_declared_in(verifier.theorem, t.name) do return
		if known := verifier.type_names[t.name]; known != nil do return size_of_type(known), size_of_type(known)
		if basic := basic_type(t.name); basic != nil {
			size = size_of_type(basic)
			return size, min(size, 2 * WORD) if basic.kind != .String else WORD
		}
		switch t.name {
		case "rawptr", "cstring", "typeid": return WORD, WORD
		case "any": return 2 * WORD, WORD
		}
		return layout_of(find_declaration(t.name), depth+1)
	case ^ast.Distinct_Type: return layout_of(t.type, depth+1)
	case ^ast.Pointer_Type, ^ast.Multi_Pointer_Type, ^ast.Proc_Type: return WORD, WORD
	case ^ast.Dynamic_Array_Type: if t.tag == nil do return size_of([dynamic]int), WORD
	case ^ast.Enum_Type: if t.base_type != nil do return layout_of(t.base_type, depth+1); else do return WORD, WORD
	case ^ast.Array_Type:
		if t.tag != nil do return
		if t.len == nil do return 2 * WORD, WORD
		n, known := known_number(constant(t.len).ast)
		if keys := read_enum(plain_name(t.len)); keys != nil do n, known = i64(array_by(keys, type_int).length), true
		size, align = layout_of(t.elem, depth+1)
		if !known || n < 0 || size > max(i64)/max(n, 1) do return 0, 0
		return n * size, align
	case ^ast.Struct_Type:
		if t.poly_params != nil || t.fields == nil || t.align != nil || t.min_field_align != nil || t.max_field_align != nil do return
		align = 1
		for field in t.fields.list {
			one, at := layout_of(field.type, depth+1)
			if one == 0 do return 0, 0
			if t.is_packed do at = 1
			align = max(align, at)
			for _ in field.names {
				if t.is_raw_union do size = max(size, one)
				else do size = (size + at - 1) / at * at + one
				if size > i64(max(i32)) do return 0, 0
			}
		}
		return (size + align - 1) / align * align, align
	}
	return
}

read_element :: proc(type: ^ast.Expr, pos: tokenizer.Pos) -> (element: ^Type, ok: bool) {
	element = read_type(type, pos) or_return
	return element, !is_map_type(element) || unsupported(pos, "'%s' inside of another type", code_of(type))
}

// For a message: the name alone doesn't say what is wrong with it.
what_it_is :: proc(type: ^ast.Expr) -> string {
	if type == nil do return "a value without a type"
	declared, what := find_declaration(plain_name(type)), ""
	if declared != nil do #partial switch t in declared.derived_expr {
	case ^ast.Union_Type:     if t.kind == .shared_nil do what = "a union with #shared_nil"
	case ^ast.Fixed_Capacity_Dynamic_Array_Type: what = "an array with a fixed capacity"
	case ^ast.Array_Type:     if t.tag != nil do what = fmt.tprintf("an array with %s", quoted(t.tag))
	}
	text := code_of(type)
	if array, is_array := type.derived_expr.(^ast.Array_Type); is_array && array.tag != nil do text = fmt.tprintf("%s%s", code_of(array.tag), text) // #soa[4]P
	return fmt.tprintf("the type '%s', which is %s,", text, what) if what != "" else fmt.tprintf("the type '%s'", text)
}

record_in_code :: proc(expression: ^ast.Expr) -> ^Record {
	call, is_call := strip_parens(expression).derived_expr.(^ast.Call_Expr)
	if !is_call do return read_record(plain_name(expression))
	arguments := make([]^Type, len(call.args))
	for &argument, i in arguments do argument = read_type(call.args[i], call.pos) or_else nil
	return read_record(plain_name(call.expr), arguments) if !slice.contains(arguments, nil) else nil
}

type_named :: proc(name: string) -> ^Type {
	if known := verifier.type_names[name]; known != nil do return known
	if basic := basic_type(name); basic != nil do return basic
	if record := read_record(name); record != nil do return type_of_record(record)
	if enumeration := read_enum(name); enumeration != nil do return type_of_enum(enumeration)
	if other := find_declaration(name); other != nil && names_a_type(other) do return read_type(other, other.pos) or_else nil
	return nil
}

// Retain the width and signedness of the underlying integer. Looking up
// the declaration avoids treating a procedure with a similar name as a cast.
declared_integer :: proc(name: string) -> ^Type {
	if known := verifier.type_names[name]; known != nil do return known if is_integer_type(known) else nil
	decl := find_declaration(name)
	if decl == nil do return nil
	if d, distinct_type := decl.derived_expr.(^ast.Distinct_Type); distinct_type do decl = d.type
	t := basic_type(plain_name(decl))
	return t if t != nil && (t.kind == .Sized || t.kind == .Int) else nil
}

names_a_type :: proc(expression: ^ast.Expr) -> bool {
	#partial switch _ in expression.derived_expr {
	case ^ast.Ident: return basic_type(plain_name(expression)) != nil
	case ^ast.Distinct_Type, ^ast.Bit_Set_Type, ^ast.Array_Type, ^ast.Dynamic_Array_Type, ^ast.Matrix_Type, ^ast.Map_Type, ^ast.Pointer_Type, ^ast.Proc_Type: return true
	}
	return false
}

read_bit_set :: proc(type: ^ast.Bit_Set_Type) -> ^Type {
	set := Type{kind = .Bit_Set}
	if range, is_range := strip_parens(type.elem).derived_expr.(^ast.Binary_Expr); is_range {
		low, low_known := known_number(constant(range.left).ast)
		high, high_known := known_number(constant(range.right).ast)
		if !low_known || !high_known do return nil
		#partial switch range.op.kind {
		case .Range_Half: high -= 1
		case .Range_Full, .Ellipsis:
		case: return nil
		}
		set.lowest, set.length = int(low), int(high - low + 1)
	} else {
		set.enumeration = read_enum(plain_name(type.elem))
		if set.enumeration == nil do return nil
		lowest, highest := slice.min(set.enumeration.numbers), slice.max(set.enumeration.numbers)
		set.lowest, set.length = int(lowest), int(highest - lowest + 1)
	}
	if set.length < 1 || set.length > 128 do return nil
	return unique_type(set)
}

array_by :: proc(keys: ^Enumeration, element: ^Type) -> ^Type {
	lowest, highest := slice.min(keys.numbers), slice.max(keys.numbers)
	return unique_type({kind = .Array, element = element, enumeration = keys, lowest = int(lowest), length = int(highest - lowest + 1)})
}

Declarations :: struct {
	by_name: map[string]struct { declaration: ^ast.Value_Decl, at: int },
	count: int,
}

// A file can have 10,000 of them, so they are only looked through once.
declaration_of :: proc(name: string) -> (declaration: ^ast.Value_Decl, at: int) {
	known := &verifier.declared
	if known.count != len(verifier.file.decls) {
		if known.count < 0 || known.count > len(verifier.file.decls) do known^ = {}
		new := verifier.file.decls[known.count:] // the others were only added behind them
		known.count = len(verifier.file.decls)
		for declaration in new {
			value_decl := declaration.derived_stmt.(^ast.Value_Decl) or_continue
			if !value_decl.is_mutable do for value, i in value_decl.values do if one := plain_name(value_decl.names[i]); one not_in known.by_name do known.by_name[one] = {value_decl, i}
		}
	}
	return expand_values(known.by_name[name])
}

find_declaration :: proc(name: string) -> ^ast.Expr {
	declaration, at := declaration_of(name)
	return declaration.values[at] if declaration != nil else nil
}

// A global's contents can change, but a fixed array's length is part of its type.
// In particular, do not add mutable initializers to declaration_of (constants).
global_array_length :: proc(name: string) -> (length: i64, found: bool) {
	if name == "" do return
	for statement in verifier.file.decls {
		d := statement.derived_stmt.(^ast.Value_Decl) or_continue
		if !d.is_mutable do continue
		for ident, i in d.names do if plain_name(ident) == name {
			type := d.type
			literal: ^ast.Comp_Lit
			if type == nil {
				if len(d.names) != len(d.values) do return
				literal = strip_parens(d.values[i]).derived_expr.(^ast.Comp_Lit) or_return
				type = literal.type
			}
			if type == nil do return
			array := type.derived_expr.(^ast.Array_Type) or_return
			if array.len == nil || array.tag != nil do return
			if count, inferred := array.len.derived_expr.(^ast.Unary_Expr); inferred && count.op.kind == .Question {
				if literal == nil do return
				for elem in literal.elems do if _, indexed := elem.derived_expr.(^ast.Field_Value); indexed do return
				return i64(len(literal.elems)), true
			}
			return known_number(constant(array.len).ast)
		}
	}
	return
}

read_enum :: proc(name: string) -> ^Enumeration {
	if enumeration, known := verifier.enumerations[name]; known do return enumeration
	value := find_declaration(name)
	if value == nil do return nil
	type, is_enum := value.derived_expr.(^ast.Enum_Type)
	return declare_members(name, type) if is_enum else nil
}

counts_from_zero :: proc(enumeration: ^Enumeration) -> bool {
	if len(enumeration.aliases) > 0 do return false // iteration counts declarations
	for number, i in enumeration.numbers do if number != i64(i) do return false
	return true
}

declare_members :: proc(name: string, type: ^ast.Enum_Type) -> ^Enumeration {
	if len(type.fields) == 0 do return nil
	members: [dynamic]string
	numbers: [dynamic]i64
	aliases: map[string]int
	next := i64(0)
	for field in type.fields {
		name, number := field, next
		if given, is_given := field.derived_expr.(^ast.Field_Value); is_given {
			name = given.field
			// A member name in an initializer refers to the earlier member
			// before any file-level constant with the same spelling.
			ref := plain_name(given.value)
			if i, ok := slice.linear_search(members[:], ref); ok do number = numbers[i]
			else if i, ok := aliases[ref]; ok do number = numbers[i]
			else do number = known_number(constant(given.value).ast) or_else min(i64)
		}
		label := plain_name(name)
		if label == "" || number == min(i64) || label in aliases || slice.contains(members[:], label) do return nil
		next = number + 1
		if i, duplicate := slice.linear_search(numbers[:], number); duplicate {
			// Z3 constructors must be distinct even when Odin names are aliases.
			aliases[label] = i
			continue
		}
		append(&members, label)
		append(&numbers, number)
	}
	enumeration := new_clone(Enumeration{name = strings.clone(name), members = members[:], numbers = numbers[:], aliases = aliases})
	verifier.enumerations[enumeration.name] = enumeration
	return enumeration
}

text_of_type :: proc(type: ^Type) -> string {
	switch type.kind {
	case .Int: return "Nat" if type.range == .Nat || type.range == .Stored_Nat else "Zahl" if type.range == .Zahl else "int"
	case .Bool: return "bool"
	case .Real: return fmt.tprintf("f%d", type.length) if type.length > 0 else "Real"
	case .String: return "string"
	case .Sized: return fmt.tprintf("%s%d", "i" if type.is_signed else "u", type.length)
	case .Bit_Set: return fmt.tprintf("bit_set[%s]", type.enumeration.name if type.enumeration != nil else fmt.tprintf("%d..=%d", type.lowest, type.lowest + type.length - 1))
	case .Array:
		if type.is_matrix do return fmt.tprintf("matrix[%d, %d]%s", type.element.length, type.length, text_of_type(type.element.element))
		return fmt.tprintf("[%s]%s", type.enumeration.name if type.enumeration != nil else fmt.tprint(type.length), text_of_type(type.element))
	case .Slice: return fmt.tprintf("[%s]%s", "dynamic" if type.is_dynamic else "", text_of_type(type.element))
	case .Map: return fmt.tprintf("map[int]%s", text_of_type(type.element))
	case .Record, .Union, .Row: return type.record.name
	case .Pointer: return fmt.tprintf("[]%s", text_of_type(type.record.arguments[0])) if is_list(type) else fmt.tprintf("^%s", type.record.name)
	case .Enum: return type.enumeration.name
	case .Unknown: return strings.trim_prefix(type.unknown.name, "opaque ")
	case .Procedure:
		params := make([]string, type.length, context.temp_allocator)
		for param, i in type.params[:type.length] do params[i] = text_of_type(param)
		return fmt.tprintf("proc(%s)%s", strings.join(params, ", ", context.temp_allocator), fmt.tprintf(" -> %s", text_of_type(type.element)) if type.element != nil else "")
	case .Nil, .Member, .Literal, .Type:
	}
	return "?"
}

// 'type' is what is declared as that, or the type itself if it has no name: union { int, string }
read_record :: proc(name: string, arguments: []^Type = nil, type: ^ast.Expr = nil) -> ^Record {
	name := name
	key := name
	for argument in arguments do key = fmt.tprintf("%s!%d", key, number_of(argument))
	if record, known := verifier.records[key]; known do return nil if record.failed else record
	value := type if type != nil else find_declaration(name)
	poly_params: ^ast.Field_List
	is_maybe := value == nil && name == "Maybe" && len(arguments) == 1
	if value != nil do #partial switch type in value.derived_expr {
	case ^ast.Struct_Type:
		if len(type.where_clauses) > 0 do return nil
		poly_params = type.poly_params
	case ^ast.Union_Type:
		if len(type.where_clauses) > 0 do return nil
		poly_params = type.poly_params
	case ^ast.Bit_Field_Type:
	case: return nil
	}
	else if !is_maybe do return nil
	inside: map[string]^Type
	if poly_params != nil do for param in poly_params.list do for param_name in param.names {
		poly, is_poly := param_name.derived_expr.(^ast.Poly_Type)
		if !is_poly || len(inside) == len(arguments) do return nil
		#partial switch t in param.type.derived_expr {
		case ^ast.Typeid_Type:
		case ^ast.Ident: if t.name != "typeid" do return nil
		case: return nil
		}
		inside[poly.type.name] = arguments[len(inside)]
	}
	if len(inside) != len(arguments) && !is_maybe do return nil
	keep_type_names()
	verifier.type_names = inside
	record := new(Record)
	record.name, record.declared_name, record.type_names = name, name, inside
	if len(arguments) > 0 {
		texts := make([]string, len(arguments))
		for argument, i in arguments do texts[i] = text_of_type(argument)
		record.name = fmt.aprintf("%s(%s)", name, strings.join(texts, ", "))
		record.arguments = slice.clone(arguments)
	}
	verifier.records[strings.clone(key)] = record
	append(&verifier.records_in_order, record)
	record.is_union = true
	if value != nil do _, record.is_union = value.derived_expr.(^ast.Union_Type)
	verifier.reading += 1
	if type, is_struct := (value.derived_expr if value != nil else nil).(^ast.Struct_Type); is_struct {
		fields: [dynamic]Param
		heap := false
		for field in type.fields.list do heap ||= field.tag.text == "`verif:\"heap\"`"
		record.is_heap = heap
		for field in type.fields.list {
			field_type := read_field_type(field.type) if !heap else read_type(field.type, field.pos) or_else nil
			if field_type == nil {
				record.failed = true
				break
			}
			for field_name in field.names {
				// e.x is e.position.x with 'using position: Vector'
				if .Using in field.flags && (field_type.kind == .Record || field_type.kind == .Pointer) && field_type.record != record do for inside in field_type.record.fields do record.promotions[inside.name] = -1 if inside.name in record.promotions else len(fields)
				append(&fields, Param{plain_name(field_name), field_type})
			}
		}
		record.fields = fields[:]
		if type.is_raw_union && !record.failed do record.failed = !read_raw_union(record)
		for field in fields do delete_key(&record.promotions, field.name)
		if heap && !record.failed do record.failed = !register_heap(record)
	} else if type, is_bit_field := (value.derived_expr if value != nil else nil).(^ast.Bit_Field_Type); is_bit_field {
		record.failed = !read_bit_field(record, type)
	} else {
		fields_ok: bool
		if is_maybe {
			record.fields, fields_ok = make([]Param, 1), true
			record.fields[0] = {strings.clone(text_of_type(arguments[0])), arguments[0]}
		} else do record.fields, fields_ok = read_variants(record, value.derived_expr.(^ast.Union_Type).variants, value.derived_expr.(^ast.Union_Type).kind)
		record.failed = !fields_ok
		record.has_no_nil = fields_ok && value != nil && value.derived_expr.(^ast.Union_Type).kind == .no_nil
	}
	record.complete = !record.failed
	verifier.reading -= 1
	if verifier.reading == 0 do for changed := true; changed; {
		changed = false
		for _, other in verifier.records do for field in (other.heap_fields if other.is_heap && !other.failed else other.fields) {
			if other.failed || field.type.record == nil || !field.type.record.failed do continue
			other.failed, other.complete, changed = true, false, true
		}
	}
	// Z3 can't have a struct with an array of itself in it. If an element only has a pointer back, like to its owner, then nobody can look behind that one, and everybody into the array.
	if verifier.reading == 0 do for other in verifier.records_in_order do if !other.is_checked && !other.failed {
		other.is_checked = true
		for &field in other.fields do if (field.type.kind == .Slice || field.type.kind == .Array || is_map_type(field.type)) && leads_to(field.type, other) {
			element := field.type.record.fields[BELONGS].type.element if is_map_type(field.type) else field.type.element
			if element.kind == .Record && !is_map_type(element) do for &back in element.record.fields do if back.type.kind == .Pointer && leads_to(back.type, other) do back.type = opaque_type(text_of_type(back.type))
			if leads_to(field.type, other) do field.type = opaque_type(text_of_type(field.type))
		}
	}
	if verifier.reading == 0 && !record.failed && !comes_to_an_end(type_of_record(record)) {
		not_verified(value.pos.line, "a '%s' has another one in it, and that one too, without an end. It needs a union with something else, or a pointer", record.name)
		record.failed = true
	}
	return nil if record.failed else record
}

// In a clause a type has no size, so a tree can have trees in it without a pointer. But there have to be some that don't.
comes_to_an_end :: proc(type: ^Type) -> bool {
	search :: proc(type: ^Type, around: ^[dynamic]^Record) -> bool {
		if type.kind == .Array do return search(type.element, around)
		if type.kind != .Record && type.kind != .Union do return true
		if type.kind == .Union && !type.record.has_no_nil do return true
		if slice.contains(around[:], type.record) do return false
		append(around, type.record)
		defer pop(around)
		for field in type.record.fields do if search(field.type, around) == (type.kind == .Union) do return type.kind == .Union
		return type.kind == .Record
	}
	around: [dynamic]^Record
	return search(type, &around)
}

// Without a pointer, so only a type in a clause can have that.
has_itself_inside :: proc(record: ^Record) -> bool {
	around: [dynamic]^Record
	append(&around, record)
	for i := 0; i < len(around); i += 1 do for field in around[i].fields if len(around) < 100 else nil {
		type := field.type.element if field.type.kind == .Array else field.type
		if type.kind != .Record && type.kind != .Union do continue
		if type.record == record do return true
		add_once(&around, type.record)
	}
	return false
}

in_another :: proc(type: ^Type) -> ^Type { return type_stored_nat if type == type_nat else type }

number_in_clause :: proc(name: string) -> ^Type {
	switch name {
	case "Nat":  return type_nat
	case "Zahl": return type_zahl
	case "Real": return type_real
	case EXACT_COMPLEX: if find_declaration(name) == nil do return complex_type(name) // the code may have its own one
	}
	return nil
}

unknown_type :: proc(name: string, is_integer := false) -> ^Type {
	key := fmt.aprintf("%s, an integer", name) if is_integer else name
	if key not_in verifier.unknown_types do verifier.unknown_types[key] = new_clone(Unknown_Type{name = name, is_integer = is_integer})
	return unique_type({kind = .Unknown, unknown = verifier.unknown_types[key]})
}

named_type :: proc(node: ^Ast_Node, name: Type_Name, depth := 0, allow_slice := false) -> (type: ^Type, ok: bool) {
	if name.is_procedure {
		made := Type{kind = .Procedure, length = len(name.arguments) - 1}
		if made.length > MAX_PARAMS || !allow_slice do return {}, clause_error(node, "a procedure can't be used here")
		given: [MAX_PARAMS]^Type
		for argument, i in name.arguments {
			if i == made.length {
				made.element = named_type(node, argument, depth + 1) or_return
				continue
			}
			given[i] = named_type(node, argument, depth + 1, allow_slice = true) or_return
		}
		made.params = given[:made.length]
		return unique_type(made), true
	}
	if name.name == "" do return {}, clause_error(node, "'%s' has no type: 'forall %s: int :: ...', or a range like 'forall %s in 0..<n :: ...'", node.text, node.text, node.text)
	if name.is_polymorphic && name.specialization != nil && verifier.type_names[name.name] != nil {
		known, wanted := verifier.type_names[name.name], named_type(node, name.specialization^, depth + 1, allow_slice) or_return
		if known == wanted || known.kind == .Slice && wanted.kind == .Slice && known.element == wanted.element do return known, true
		return {}, clause_error(node, "'%s' isn't '%s'", text_of_type(known), text_of_type_name(name))
	}
	if name.name == "typeid" do return type_typeid, true
	type = number_in_clause(name.name) if name.inside == nil else named_type(node, name.inside^, depth + 1) or_return
	if type == nil do for &declaration in verifier.types do if declaration.name == name.name && declaration.in_odin == nil {
		if declaration.is_alias {
			if depth > 10 do return {}, clause_error(node, "the type '%s' is a part of itself", name.name)
			type = named_type(node, declaration.alias, depth + 1) or_return
			break
		}
		type = unknown_type(declaration.name)
		break
	}
	if type == nil && len(name.arguments) > 0 {
		arguments := make([]^Type, len(name.arguments))
		for argument, i in name.arguments do arguments[i] = in_another(named_type(node, argument, depth + 1) or_return)
		if record := read_record(name.name, arguments); record != nil && (record.complete || verifier.reading > 0) do type = type_of_record(record)
	}
	if type == nil && name.is_polymorphic {
		type = verifier.type_names[name.name]
		if type == nil do return {}, clause_error(node, "it isn't known here what '$%s' is", name.name)
	}
	if type == nil do type = type_named(name.name)
	if type == nil {
		record := verifier.records[name.name]
		if record != nil && record.unsupported_field != "" {
			if record.unsupported_why != "" do return {}, clause_error(node, "'%s' can't be used, because the type of its field '%s' can't be in a struct: %s", name.name, record.unsupported_field, record.unsupported_why)
			return {}, clause_error(node, "'%s' can't be used, because the type of its field '%s' isn't supported in a struct", name.name, record.unsupported_field)
		}
		return {}, clause_error(node, "'%s' isn't a type that can be used here", name.name)
	}
	if name.is_pointer {
		if type.kind == .Slice || type.kind == .Procedure || type.kind == .Pointer || type.kind == .Map do return {}, clause_error(node, "'^%s' isn't a type that can be used here", name.name)
		type = pointer_type(type)
	} else if type.kind == .Record && len(type.record.heap_fields) > 0 do return {}, clause_error(node, "a heap record must be used through a pointer")
	switch {
	case name.counted_by != "":
		length, is_known := number_of_type(verifier.type_names[name.counted_by])
		if !is_known do return {}, clause_error(node, "it isn't known here how many '$%s' is", name.counted_by)
		type = unique_type({kind = .Array, element = in_another(type), length = length})
	case name.length != nil && name.length.type == .Ident && read_enum(name.length.text) != nil: type = array_by(read_enum(name.length.text), in_another(type))
	case name.length != nil:
		length := evaluate_node(name.length, &Scope{theorem = new(Theorem)}) or_return
		n, is_known := known_number(length.ast)
		if !is_known || n < 0 do return {}, clause_error(node, "the length of an array has to be a known number")
		type = unique_type({kind = .Array, element = in_another(type), length = int(n)})
	case name.is_map && type.kind != .Map && (name.key != nil || has_maps_in_code()):
		key := named_type(node, name.key^, depth + 1) or_return if name.key != nil else nil
		if key != nil && !can_be_key(key) do return {}, clause_error(node, "'%s' can't be the key of a map here", text_of_type(key))
		type = map_of(type, key)
	case (name.is_map || name.is_elements) && type.kind != .Map: type = unique_type({kind = .Map, element = in_another(type)})
	case name.is_slice && allow_slice && type.kind != .Slice: type = unique_type({kind = .Slice, element = in_another(type)})
	case name.is_map, name.is_elements, name.is_slice: return {}, clause_error(node, "'%s' can't be used here: a slice can only be a parameter itself, and no part of another type", text_of_type_name(name))
	}
	return type if type != type_stored_nat else type_nat, true
}

sort_of :: proc(type: ^Type) -> ^z3.Sort {
	if sort := encodings.sorts[type]; sort != nil do return sort
	// make_sort can grow the same table while looking up an element type.
	sort := make_sort(type)
	encodings.sorts[type] = sort
	return sort
}

make_sort :: proc(type: ^Type) -> ^z3.Sort {
	switch type.kind {
	case .Row: return z3.mk_bv_sort(z3_context, u32(type.length))
	case .Sized, .Bit_Set: return z3.mk_bv_sort(z3_context, u32(type.length)) if is_bits(type) else int_sort
	case .Int:  return int_sort if type != type_stored_nat else z3.mk_uninterpreted_sort(z3_context, symbol("Nat!"))
	case .Bool: return bool_sort
	case .Real:
		if ieee_float(type) do return z3.mk_fpa_sort(z3_context, u32(float_format(type.length).exponent_bits), u32(float_format(type.length).digits))
		verifier.has_reals = true
		return real_sort
	case .String: return z3.mk_string_sort(z3_context)
	case .Slice, .Array, .Map: return z3.mk_array_sort(z3_context, sort_of(key_of(type)), kept_sort(type.element))
	case .Record, .Union:
		declare_record(type.record)
		return type.record.sort
	case .Pointer:
		declare_pointer(type.record)
		return type.record.pointer_sort
	case .Enum:
		declare_enum(type.enumeration)
		return type.enumeration.sort
	case .Unknown:
		if type.unknown.is_integer do return int_sort
		if type.unknown.sort == nil do type.unknown.sort = z3.mk_uninterpreted_sort(z3_context, symbol(type.unknown.name))
		return type.unknown.sort
	case .Procedure: return int_sort
	case .Type: return bool_sort
	case .Nil, .Member, .Literal:
	}
	panic("there are no values of this type")
}

declare_enum :: proc(enumeration: ^Enumeration) {
	if enumeration.sort != nil do return
	names, testers := make([]^z3.Symbol, len(enumeration.members)), make([]^z3.Func_Decl, len(enumeration.members))
	for member, i in enumeration.members do names[i] = symbol(fmt.tprintf("%s.%s", enumeration.name, member))
	enumeration.values = make([]^z3.Func_Decl, len(names))
	enumeration.sort = z3.mk_enumeration_sort(z3_context, symbol(enumeration.name), u32(len(names)), raw_data(names), raw_data(enumeration.values), raw_data(testers))
}

declare_record :: proc(record: ^Record) { if record.sort == nil do declare_datatypes(type_of_record(record)) }
declare_pointer :: proc(record: ^Record) { if record.pointer_sort == nil do declare_datatypes(type_of_pointer(record)) }

// Structs can point to each other, so Z3 has to get all of them at once.
declare_datatypes :: proc(type: ^Type) {
	is_declared :: proc(type: ^Type) -> bool { return (type.record.pointer_sort if type.kind == .Pointer else type.record.sort) != nil }
	types: [dynamic]^Type
	append(&types, type)
	for i := 0; i < len(types); i += 1 do for field in types[i].record.fields {
		if field.type.record != nil && field.type.kind != .Row && !is_declared(field.type) && !slice.contains(types[:], field.type) do append(&types, field.type)
	}
	joined_symbol :: proc(parts: ..any) -> ^z3.Symbol { return symbol(fmt.tprint(..parts, sep = "_")) }
	make_constructor :: proc(types: []^Type, name: string, is_name: ^z3.Symbol, fields: []Param, field_names: []^z3.Symbol) -> ^z3.Constructor {
		sorts, refs := make([]^z3.Sort, len(fields)), make([]u32, len(fields))
		for field, i in fields {
			position, is_new := slice.linear_search(types, field.type)
			if is_new do refs[i] = u32(position)
			else do sorts[i] = kept_sort(field.type)
		}
		return z3.mk_constructor(z3_context, symbol(name), is_name, u32(len(fields)), raw_data(field_names), raw_data(sorts), raw_data(refs))
	}
	names := make([]^z3.Symbol, len(types))
	sorts := make([]^z3.Sort, len(types))
	lists := make([]^z3.Constructor_List, len(types))
	constructors := make([][dynamic]^z3.Constructor, len(types))
	for t, i in types {
		prefix := "pointer" if t.kind == .Pointer else "union" if t.kind == .Union else "struct"
		record := t.record
		names[i] = joined_symbol(prefix, record.name)
		if t.kind != .Record && !(t.kind == .Union && record.has_no_nil) {
			nothing := record.name if t.kind == .Pointer else fmt.tprintf("union_%s", record.name)
			append(&constructors[i], make_constructor(types[:], fmt.tprintf("nil_%s", nothing), joined_symbol("is_nil", nothing), nil, nil))
		}
		field_names := make([]^z3.Symbol, len(record.fields))
		for field, j in record.fields do field_names[j] = joined_symbol(prefix, record.name, field.name)
		if t.kind == .Union do for field, j in record.fields {
			append(&constructors[i], make_constructor(types[:], fmt.tprintf("make_union_%s_%s", record.name, field.name), joined_symbol("is_union", record.name, field.name), record.fields[j:][:1], field_names[j:][:1]))
		}
		else do append(&constructors[i], make_constructor(types[:], fmt.tprintf("make_%s_%s", prefix, record.name), joined_symbol("is", prefix, record.name), record.fields, field_names))
		lists[i] = z3.mk_constructor_list(z3_context, u32(len(constructors[i])), raw_data(constructors[i][:]))
	}
	z3.mk_datatypes(z3_context, u32(len(types)), raw_data(names), raw_data(sorts), raw_data(lists))
	for t, i in types {
		record := t.record
		getters := make([]^z3.Func_Decl, len(record.fields))
		tester: ^z3.Func_Decl
		if t.kind != .Record && !(t.kind == .Union && record.has_no_nil) do z3.query_constructor(z3_context, constructors[i][0], 0, &record.make_nil, &record.is_nil, nil)
		switch {
		case t.kind == .Pointer:
			record.pointer_sort, record.pointer_getters = sorts[i], getters
			z3.query_constructor(z3_context, constructors[i][1], u32(len(getters)), &record.make_pointer, &tester, raw_data(getters))
		case t.kind == .Union:
			record.sort, record.getters = sorts[i], getters
			record.makers, record.testers = make([]^z3.Func_Decl, len(getters)), make([]^z3.Func_Decl, len(getters))
			for _, j in getters do z3.query_constructor(z3_context, constructors[i][j + int(!record.has_no_nil)], 1, &record.makers[j], &record.testers[j], &getters[j])
		case:
			record.sort, record.getters = sorts[i], getters
			z3.query_constructor(z3_context, constructors[i][0], u32(len(getters)), &record.make, &tester, raw_data(getters))
		}
		for constructor in constructors[i] do z3.del_constructor(z3_context, constructor)
		z3.del_constructor_list(z3_context, lists[i])
	}
}

// for Z3, as a pointer or as a union
is_declared :: proc(record: ^Record) -> bool { return record.make_nil != nil || record.is_union && record.sort != nil }
find_field :: proc(record: ^Record, name: string) -> int { for field, i in record.fields do if field.name == name do return i; return -1 }

Enclosing_Type :: struct { type: ^Type, outer: ^Enclosing_Type }

has_inside :: proc(type: ^Type, kinds: bit_set[Kind], outer: ^Enclosing_Type = nil) -> bool {
	if type.kind in kinds do return true
	// A recursive field can lead back to a type whose other fields we are still visiting.
	for parent := outer; parent != nil; parent = parent.outer do if parent.type == type do return false
	here := Enclosing_Type{type, outer}
	if type.kind == .Record || type.kind == .Union do for field in type.record.fields do if has_inside(field.type, kinds, &here) do return true
	return type.element != nil && type.kind != .Procedure && has_inside(type.element, kinds, &here)
}
// Can a value of this type hold a pointer to something in a variable of the other one? A ^Node can't lead into a Tree that only has pointers to nodes.
can_lead_into :: proc(type: ^Type, variable: ^Record, outer: ^Enclosing_Type = nil) -> bool {
	for parent := outer; parent != nil; parent = parent.outer do if parent.type == type do return false
	here := Enclosing_Type{type, outer}
	if type.kind == .Unknown do return true
	if type.kind == .Pointer && (type.record == nil || variable == nil || is_part_of(type.record, variable)) do return true
	if type.record != nil {
		if type.record.unsupported_field != "" do return true
		for fields in ([2][]Param{type.record.fields, type.record.heap_fields}) do for field in fields do if can_lead_into(field.type, variable, &here) do return true
	}
	return type.element != nil && type.kind != .Procedure && can_lead_into(type.element, variable, &here)
}

// The struct itself, what is in it, and what its pointers lead to, apart from nodes with the tag: they are somewhere else, and have an address.
is_part_of :: proc(part, whole: ^Record) -> bool {
	inside :: proc(part: ^Record, type: ^Type, outer: ^Enclosing_Type) -> bool {
		if type.kind == .Unknown do return true
		if heap_pointer(type) do return false
		for parent := outer; parent != nil; parent = parent.outer do if parent.type == type do return false
		here := Enclosing_Type{type, outer}
		if type.record != nil {
			if type.record == part || type.record.unsupported_field != "" do return true
			for field in type.record.fields do if inside(part, field.type, &here) do return true
		}
		return type.element != nil && type.kind != .Procedure && inside(part, type.element, &here)
	}
	if part == whole || part.is_holder || whole.unsupported_field != "" do return true
	for field in whole.fields do if inside(part, field.type, nil) do return true
	return false
}

has_array :: proc(type: ^Type) -> bool { return has_inside(type, {.Array}) }
has_pointer :: proc(type: ^Type) -> bool { return has_inside(type, {.Pointer}) }
has_struct :: proc(type: ^Type) -> bool { return has_inside(type, {.Record, .Pointer, .Union}) }
