package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"
import "z3"

/*
SLICES IN SOMETHING ELSE

	Stack :: struct { items: [dynamic]int, name: string }
	rows: [][]int

In there a slice is one value for Z3: its elements, its length, and the number of the memory that it is in. With b := a both structs have the
same memory, so whoever writes to b.items changes a.items too. Every slice that could be in the memory that is written gets new elements then,
see note_write(), and the ones with another number keep theirs:

	GIVEN_BACK		nobody may use it any more, after delete(s.items) or an append that needs more space
	up to 0			it was there at the beginning. 0 is nil
	IN_ARRAYS		all arrays in variables. A struct can't get a slice of one
	from 2 on		new memory, and each one gets a number that is larger than all before: state.memory

Two slices that have a variable of their own never share anything, that is how it always was, see places.odin.

A TYPE THAT ISN'T SUPPORTED

A field can have any type. If 1prover doesn't know it, then its value is opaque: it can be copied, and that is all.
*/

GIVEN_BACK :: -(1 << 62)
IN_ARRAYS :: 1

Kept_Slice :: struct {
	sort: ^z3.Sort,
	make: ^z3.Func_Decl,
	parts: [3]^z3.Func_Decl, // the elements, the length, the memory
}

kept_sort :: proc(type: ^Type) -> ^z3.Sort {
	if type.kind != .Slice do return sort_of(type)
	return slice_encoding(type).sort
}

slice_encoding :: proc(type: ^Type) -> Kept_Slice {
	if kept, found := encodings.slices[type]; found do return kept
	name := fmt.tprintf("slice_%d", number_of(type))
	names := [3]^z3.Symbol{symbol(fmt.tprintf("elements_of_%s", name)), symbol(fmt.tprintf("len_of_%s", name)), symbol(fmt.tprintf("memory_of_%s", name))}
	sorts := [3]^z3.Sort{sort_of(type), int_sort, int_sort}
	kept: Kept_Slice
	kept.sort = z3.mk_tuple_sort(z3_context, symbol(name), 3, &names[0], &sorts[0], &kept.make, &kept.parts[0])
	encodings.slices[type] = kept
	return kept
}

kept_slice :: proc(value: Value) -> Term {
	kept := slice_encoding(value.type)
	length := argument(value.len, 0) if is_app_of(value.len, encodings.limits[type_length]) else value.len
	if is_app_of(value.ast, kept.parts[0]) { // taken apart and put together again
		whole := argument(value.ast, 0)
		if length == apply(kept.parts[1], whole) && value.memory == apply(kept.parts[2], whole) do return whole
	}
	return apply(kept.make, value.ast, length, value.memory if value.memory != nil else fresh_constant("memory", int_sort))
}

// What is in a field or an element, as a value of the code
loaded :: proc(value: Value) -> Value {
	if value.kind != .Slice || value.len != nil do return as_int(value)
	kept := slice_encoding(value.type)
	parts: [3]Term
	for &part, i in parts do part = argument(value.ast, i) if is_app_of(value.ast, kept.make) else apply(kept.parts[i], value.ast)
	if len(verifier.memories.tables) + len(verifier.memories.shapes) > 0 do parts[1], parts[2] = as_it_was(parts[1]), as_it_was(parts[2])
	length := to_int({type = type_length, ast = parts[1]}).ast if is_operation(parts[1], z3.OP_DT_ACCESSOR) else parts[1]
	return {type = value.type, is_loose = has_numbers(value.type.element), ast = parts[0], len = length, memory = parts[2]}
}

// The length or the memory of rows[y], from when it got there: w after rows[y] = make([]int, w), whatever was written to rows[y][x] since then.
as_it_was :: proc(part: Term) -> Term {
	part := part
	for _ in 0..<20 {
		element := part
		for is_application(element) && is_operation(element, z3.OP_DT_ACCESSOR) do element = argument(element, 0)
		if element == part || !is_application(element) || !is_operation(element, z3.OP_SELECT) do return part
		table, index := argument(element, 0), argument(element, 1)
		before: Term
		if shape, is_known := verifier.memories.shapes[table]; is_known do before = element_at(shape, index)
		else if store, is_known := verifier.memories.tables[table]; is_known && is_operation(store, z3.OP_STORE) {
			if argument(store, 1) == index do before = argument(store, 2)
			else if simplified(equal(argument(store, 1), index)) == false_formula do before = element_at(argument(store, 0), index)
		}
		if before == nil do return part
		part = simplified(replaced(part, {element}, {before}))
	}
	return part
}

element_of :: proc(whole: Value, index: Term) -> Value {
	element := Value{type = whole.type.element, ast = element_in_table(whole.ast, index)}
	return element if whole.kind == .Slice && !whole.is_loose && element.kind != .Slice else loaded(element)
}

opaque_type :: proc(name: string) -> ^Type {
	made := unknown_type(fmt.aprintf("opaque %s", name))
	made.unknown.is_opaque = true
	return made
}

// Would Z3 need the type itself for this part of it?
leads_to :: proc(type: ^Type, record: ^Record) -> bool {
	seen: [dynamic]^Type
	append(&seen, type)
	for i := 0; i < len(seen); i += 1 {
		if seen[i].record == record do return true
		if seen[i].record != nil do for field in seen[i].record.fields do add_once(&seen, field.type)
		if seen[i].element != nil && seen[i].kind != .Procedure do add_once(&seen, seen[i].element)
	}
	return false
}

read_field_type :: proc(type: ^ast.Expr) -> ^Type {
	be_quiet()
	read, ok := read_type(type, type.pos)
	name, _ := strings.replace_all(code_of(type), "\n", " ")
	return read if ok else opaque_type(name)
}

Memories :: struct {
	count: int, // the number of the last one that was made
	made: map[Term]bool, // is it on the stack, like the one of []int{1, 2}?
	newest: map[Term]Term, // no number in this constant is larger
	tables: map[Term]Term, // what such a constant is: the table before it with another element
	shapes: map[Term]Term, // the table before a write to elements of its slices: the length and the memory of each slice stay
	facts: map[Term]Term, // what Z3 has to know about a number that is there from before
	all, changed: [dynamic]Term, // the ones of the parameters at the beginning, and of those that may be written
	ours: map[Term]bool, // in this constant every slice may be written, however deep it is
	has_slices_of: map[[2]^Type]bool,
	mixed: map[Term]Mixed, // elements that nobody knows after a write to others, for the hint at a failure
	are_counted: bool, // somebody else can have made some too, and there is something that could have them
}

Mixed :: struct { name, written: string, line: int }

// Is there a slice in it that could share elements with one of these?
has_slices_of :: proc(type, element: ^Type) -> bool {
	memories := &verifier.memories
	known, is_known := memories.has_slices_of[{type, element}]
	if is_known do return known
	seen: [dynamic]^Type
	append(&seen, type)
	for i := 0; i < len(seen) && !known; i += 1 {
		known = seen[i].kind == .Slice && may_overlap(seen[i].element, element)
		if seen[i].record != nil do for field in seen[i].record.fields do add_once(&seen, field.type)
		if seen[i].element != nil && seen[i].kind != .Procedure do add_once(&seen, seen[i].element)
	}
	memories.has_slices_of[{type, element}] = known
	return known
}

has_inner_slices :: proc(type: ^Type) -> bool { return type.kind != .Slice && has_inside(type, {.Slice}) || type.kind == .Slice && has_inside(type.element, {.Slice}) }

Own_Slice :: struct { slice: Value, path: []Step }

// The slices that it has itself, and not behind a pointer or in an array: for these is_all is false.
own_slices :: proc(value: Value, found: ^[dynamic]Own_Slice, path: []Step = nil) -> (is_all: bool) {
	if value.type == nil || !has_inside(value.type, {.Slice}) do return true
	if value.kind == .Slice {
		append(found, Own_Slice{value, path})
		return !has_inside(value.type.element, {.Slice})
	}
	if value.kind != .Record || is_map(value) do return false
	is_all = true
	for _, i in value.record.fields do is_all &= own_slices(get_field(value, i), found, slice.concatenate([][]Step{path, {{field = i}}}))
	return
}

// What a procedure can keep in something else. Everybody writes to an array without asking who has a slice of it, and nobody looks at what is
// in an element again before the return.
may_be_kept :: proc(state: ^State, value: Value, source: ^ast.Expr, is_element := false) -> (ok: bool) {
	pos := source.pos
	must_be_only_one(source, value) or_return
	if value.type == nil || verifier.defining != nil || !has_inside(value.type, {.Slice}) do return true
	if value.kind == .Slice && value.len != int_const(0) && (value.memory == nil || value.memory == int_const(IN_ARRAYS)) do return unsupported(pos, "a part of an array, or a slice literal in a loop, in something else")
	return !is_element || must_outlive_return(state, value, pos.line, "an element of something else")
}

// At the beginning of a procedure. Nobody has to know the memory of a parameter if nothing else could have it too.
begin_memories :: proc(state: ^State, theorem: ^Theorem) {
	memories := &verifier.memories
	memories.count, state.memory = IN_ARRAYS, int_const(IN_ARRAYS)
	memories.are_counted = can_share_memory(theorem)
	if memories.are_counted do for &binding in state.env {
		if binding.value.type != nil && binding.value.kind == .Slice {
			binding.value.memory = fresh_constant("memory", int_sort)
			memories.newest[binding.value.memory] = int_const(0)
		}
		found: [dynamic]Own_Slice
		_ = own_slices(binding.value, &found)
		for one in found {
			append(&memories.all, one.slice.memory)
			if theorem.changed[binding.name] do append(&memories.changed, one.slice.memory)
		}
		if theorem.changed[binding.name] do memories.ours[binding.value.ast] = true
	}
}

can_share_memory :: proc(theorem: ^Theorem) -> bool {
	be_quiet()
	for ident in find_all(theorem.lit, ^ast.Ident) {
		if type := theorem.type_names[ident.name]; type != nil && has_inner_slices(type) do return true
		if called := find_any_procedure(ident.name); called != nil {
			for param in called.params do if has_inner_slices(param.type) do return true
			if called.has_result && has_inner_slices(called.result.type) do return true
		} else if struct_type, is_struct := find_struct(ident.name); is_struct && len(find_all(struct_type, ^ast.Array_Type)) + len(find_all(struct_type, ^ast.Dynamic_Array_Type)) > 0 do return true
	}
	for array in find_all(theorem.lit, ^ast.Array_Type) do if array.len == nil && len(find_all(array.elem, ^ast.Array_Type)) > 0 do return true
	for param in theorem.params do if has_inner_slices(param.type) do return true
	return false
}

find_struct :: proc(name: string) -> (type: ^ast.Struct_Type, is_one: bool) {
	declared := find_declaration(name)
	if declared == nil do return
	type, is_one = declared.derived_expr.(^ast.Struct_Type)
	return
}

new_memory :: proc(state: ^State, is_on_stack := false) -> Term {
	if state.memory == nil do return nil
	verifier.memories.count += 1
	number := int_const(i64(verifier.memories.count))
	state.memory = number if is_number(state.memory) else add(state.memory, number)
	verifier.memories.made[state.memory] = is_on_stack
	return state.memory
}

// In a call, or in all the rounds before this one
others_make_memory :: proc(state: ^State) -> (are_counted: bool) {
	if state.memory == nil || !verifier.memories.are_counted do return
	before := state.memory
	state.memory = fresh_constant("memory", int_sort)
	assume(state, at_most(before, state.memory))
	return true
}

// No slice in there has a larger number than the newest one when its constant was made.
note_newest :: proc(state: ^State, value: Value) {
	if state.memory == nil do return
	verifier.memories.newest[value.ast] = state.memory
	fact := every_slice(&Every{says = proc(every: ^Every, slice: Value) -> Term { return and(is_empty_if_nil(slice), at_most(slice.memory, every.memory)) if slice.memory != nil else true_formula }, memory = state.memory}, value)
	if value.kind == .Slice || value.kind == .Array || contains_quantifier(fact) do verifier.memories.facts[value.ast] = fact
}

newest_in :: proc(a: Term) -> Term { return a if is_number(a) else verifier.memories.newest[whole_of(a)] }

// t in t.rows[i].cells
whole_of :: proc(a: Term) -> Term {
	a := a
	for is_application(a) && argument_count(a) > 0 && (is_operation(a, z3.OP_DT_ACCESSOR) || is_operation(a, z3.OP_SELECT)) do a = argument(a, 0)
	return a
}

// May all slices in it be written?
are_ours :: proc(path: Term, value: Value) -> bool {
	if value.type == nil || !has_inside(value.type, {.Slice}) do return true
	whole := whole_of(value.ast)
	if verifier.memories.ours[whole] || is_operation(whole, z3.OP_CONST_ARRAY) && is_operation(argument(whole, 0), z3.OP_DT_CONSTRUCTOR) && argument_count(argument(whole, 0)) == 3 && argument(argument(whole, 0), 2) == int_const(0) do return true
	if value.kind == .Slice && !has_inside(value.type.element, {.Slice}) do return value.memory != nil && (slice.contains(verifier.memories.changed[:], value.memory) || is_known_here(path, is_new_memory(value.memory)))
	if value.kind != .Record || is_map(value) do return false
	for _, i in value.record.fields do if !are_ours(path, get_field(value, i)) do return false
	return true
}

is_new_memory :: proc(memory: Term) -> Term { return or(equal(memory, int_const(0)), less(int_const(IN_ARRAYS), memory)) } // nil has nothing that could be written

is_known_here :: proc(path, condition: Term) -> bool {
	simple := simplified(condition)
	return simple == true_formula || simple != false_formula && is_sure(learned_from(path), simple)
}

learn_memory :: proc(slice: Value) -> (newest: Term) {
	memory := slice.memory
	newest = newest_in(memory)
	if is_number(memory) do return
	fact := is_empty_if_nil(slice)
	if newest != nil do fact = and(fact, and(less(int_const(GIVEN_BACK), memory), at_most(memory, newest)))
	verifier.memories.facts[memory] = fact
	return
}

is_empty_if_nil :: proc(slice: Value) -> Term { return implies(equal(slice.memory, int_const(0)), equal(slice.len, int_const(0))) }

has_other_memory :: proc(path: Term, a, b: Value) -> Term {
	if a.memory == nil || b.memory == nil do return false_formula
	if a.memory == b.memory do return equal(a.memory, int_const(0))
	first, second := learn_memory(a), learn_memory(b)
	if first != nil && is_known_here(path, less(first, b.memory)) || second != nil && is_known_here(path, less(second, a.memory)) do return true_formula
	return simplified(not(equal(a.memory, b.memory)))
}

// Something about every slice in there, however deep it is.
Every :: struct {
	says: proc(every: ^Every, slice: Value) -> Term,
	about_others: proc(every: ^Every, value: Value) -> Term, // for a map or a union, where nobody can look at each one
	element: ^Type, // only about the slices that can share something with a slice of these, if there is one
	slice: Value,
	tables: []Value,
	path, memory: Term,
}

every_slice :: proc(every: ^Every, value: Value) -> Term {
	if value.type == nil || !has_inside(value.type, {.Slice}) || every.element != nil && !has_slices_of(value.type, every.element) do return true_formula
	if value.kind == .Record && !is_map(value) {
		all := true_formula
		for _, i in value.record.fields do all = and(all, every_slice(every, get_field(value, i)))
		return all
	}
	if value.kind != .Slice && value.kind != .Array do return every.about_others(every, value) if every.about_others != nil else true_formula
	own := every.says(every, value) if value.kind == .Slice && (every.element == nil || may_overlap(value.type.element, every.element)) else true_formula
	k := fresh_constant("k", int_sort)
	inside := every_slice(every, element_of(value, k))
	if inside == true_formula do return own
	return and(own, for_all({k}, element_pattern(value, k), implies(is_index(k, length_of(value)), inside)))
}

is_index :: proc(k, length: Term) -> Term { return and(at_most(int_const(0), k), less(k, length)) }

// After a store or for an empty table Z3 finds a better one itself.
element_pattern :: proc(table: Value, k: Term) -> []^z3.Pattern {
	if whole := whole_of(table.ast); argument_count(whole) > 0 || !allowed_in_pattern(table.ast) do return nil
	return slice.clone([]^z3.Pattern{pattern(element_at(table.ast, k))})
}

// is_disjoint(a, b): nothing that b has is an element of a.
is_apart_from :: proc(path: Term, a, b: Value) -> Term {
	if !has_slices_of(b.type, a.type.element) do return true_formula
	if a.memory == nil do return false_formula
	learn_memory(a)
	if newest := newest_in(b.ast); b.kind != .Slice && newest != nil && is_known_here(path, less(newest, a.memory)) do return true_formula
	return every_slice(&Every{
		says = proc(every: ^Every, slice: Value) -> Term { return or(equal(slice.len, int_const(0)), has_other_memory(every.path, every.slice, slice)) },
		about_others = proc(every: ^Every, value: Value) -> Term {
			newest := newest_in(value.ast)
			if newest != nil && is_known_here(every.path, less(newest, every.slice.memory)) do return true_formula
			outside := apply(function(fmt.tprintf("is_outside_%d!", number_of(value.type)), {int_sort, sort_in(value.ast)}, bool_sort), every.slice.memory, value.ast)
			return or(less(newest, every.slice.memory), outside) if newest != nil else outside
		},
		element = a.type.element, slice = a, path = path,
	}, b)
}

are_all_new :: proc(before: Term, value: Value) -> Term {
	return every_slice(&Every{says = proc(every: ^Every, slice: Value) -> Term { return or(and(equal(slice.memory, int_const(0)), equal(slice.len, int_const(0))), less(every.memory, slice.memory)) }, memory = before}, value)
}

// No two elements of a table share memory.
are_all_apart :: proc(table: Value) -> Term {
	i, j := fresh_constant("i", int_sort), fresh_constant("j", int_sort)
	its, others: [dynamic]Own_Slice
	_ = own_slices(element_of(table, i), &its)
	_ = own_slices(element_of(table, j), &others)
	all := true_formula
	for a in its do for b in others do if may_overlap(a.slice.type.element, b.slice.type.element) {
		all = and(all, or(equal(a.slice.memory, int_const(0)), not(equal(a.slice.memory, b.slice.memory))))
	}
	length := length_of(table)
	patterns: []^z3.Pattern
	if element_pattern(table, i) != nil do patterns = {pattern(element_at(table.ast, i), element_at(table.ast, j))}
	return for_all({i, j}, patterns, implies(and(not(equal(i, j)), and(is_index(i, length), is_index(j, length))), all))
}

// A slice that comes from a call is new, or one of the arguments had it.
assume_memory_of_call :: proc(state: ^State, value: Value, args: []Binding, before: Term) {
	has_any := false
	are_args_ours := true
	for arg in args do has_any ||= arg.value.type != nil && has_inside(arg.value.type, {.Slice})
	for arg in args do are_args_ours &&= are_ours(state.path, arg.value)
	if are_args_ours do verifier.memories.ours[value.ast] = true
	if !has_any {
		assume(state, are_all_new(before, value))
		return
	}
	found: [dynamic]Own_Slice
	_ = own_slices(value, &found)
	search: for one in found do if one.slice.memory != int_const(GIVEN_BACK) {
		allowed := or(and(equal(one.slice.memory, int_const(0)), equal(one.slice.len, int_const(0))), less(before, one.slice.memory))
		for arg in args {
			its: [dynamic]Own_Slice
			if !own_slices(arg.value, &its) do continue search
			for other in its do if other.slice.memory == nil do continue search
			else do allowed = or(allowed, equal(one.slice.memory, other.slice.memory))
		}
		assume(state, allowed)
	}
}

/*
AFTER A WRITE

Somebody has written to elements of a slice, or has given its memory back. 'at' is the place of that slice, and it has its new value already or
gets it soon. All others that could have the same memory don't know their elements any more.
*/
Write :: struct {
	slice: Value, // before it
	is_any: bool, // then slice only says which type it has, and it can be any that is in these, or any at all without them
	tables: []Value,
	at: Place,
	name: string, // of the slice, like s.items
	is_given_back: bool,
	line: int,
	after: map[Term]Term, // the same elements are still the same in every copy
}

note_write :: proc(state: ^State, env: []Binding, write: ^Write) {
	is_owner := !write.is_any && len(write.at.path) == 0 && write.at.variable >= 0 && env[write.at.variable].name != SHARED
	for &binding, i in env {
		_, is_place := binding.value.special.(^Place)
		if is_place || binding.value.type == nil || binding.ghost_type != nil do continue
		// Two variables with slices of their own don't share anything.
		if is_owner && i != write.at.variable && binding.name != SHARED && binding.value.kind == .Slice && !has_slices_of(binding.value.type.element, write.slice.type.element) do continue
		if write.name == "" do write.name = name_of_place(env, write.at)
		value := after_write(state, binding.value, write, binding.name, write.at.path, i == write.at.variable) or_continue
		binding.value = value
		for &other, j in env do if place, is_one := other.value.special.(^Place); is_one && j > i && place.variable == i do other.value = value_there(env, place, other.value.len)
	}
}

after_write :: proc(state: ^State, value: Value, write: ^Write, name: string, path: []Step, is_here: bool) -> (after: Value, is_other: bool) {
	after = value
	element := write.slice.type.element
	if is_here && len(path) == 0 && !write.is_any || !has_slices_of(value.type, element) do return
	if value.kind == .Record && !is_map(value) {
		for field, i in value.record.fields {
			is_inside := is_here && len(path) > 0 && path[0].index == nil && path[0].field == i
			part := after_write(state, get_field(value, i), write, fmt.tprintf("%s.%s", name, field.name), path[1:] if is_inside else nil, is_inside) or_continue
			after, is_other = with_field(after, i, part), true
		}
		return
	}
	apart := is_apart_from_write(state.path, write, value)
	if is_known_here(state.path, apart) do return
	is_one := value.kind == .Slice && !has_slices_of(value.type.element, element)
	if write.is_given_back && !is_one do has_to_hold(state, apart, write.line, fmt.tprintf("'%s' could still have the memory that is given back here, if nothing says is_disjoint(%s, %s)", name, write.name, name))
	if value.ast not_in write.after {
		changed := fresh(state, name, value.type, value.len)
		verifier.memories.ours[changed.ast] = are_ours(state.path, value)
		if apart != false_formula && !contains_quantifier(apart) do assume(state, implies(apart, equal(changed.ast, value.ast)))
		if (value.kind == .Slice || value.kind == .Array) && has_slices_of(value.type.element, element) {
			// Its elements are only these values if nobody could write to them as a whole.
			is_whole := value.kind == .Array || !may_overlap(value.type.element, element)
			is_other := true_formula if is_whole else false_formula if write.is_any else has_other_memory(state.path, write.slice, value)
			if is_other != false_formula do for_all_elements(state, changed, value, write, path if is_here else nil, is_here, is_other)
			if is_other == true_formula do verifier.memories.shapes[changed.ast] = value.ast
		}
		write.after[value.ast] = changed.ast
		verifier.memories.mixed[changed.ast] = {fmt.aprint(name), write.name, write.line}
	}
	after.ast = write.after[value.ast]
	if write.is_given_back && is_one do after.memory = simplified(if_then_else(has_other_memory(state.path, write.slice, value), value.memory if value.memory != nil else int_const(0), int_const(GIVEN_BACK)))
	return after, true
}

is_apart_from_write :: proc(path: Term, write: ^Write, value: Value) -> Term {
	if !write.is_any do return is_apart_from(path, write.slice, value)
	if len(write.tables) == 0 do return false_formula
	every := Every{says = proc(every: ^Every, slice: Value) -> Term { 
		apart := true_formula
		for table in every.tables do apart = and(apart, is_apart_from(every.path, slice, table))
		return or(equal(slice.len, int_const(0)), apart)
	}, about_others = proc(every: ^Every, value: Value) -> Term { return false_formula }, element = write.slice.type.element, tables = write.tables, path = path}
	return every_slice(&every, value)
}

// Each element of a table stays what it is, apart from the elements of slices with the memory that was written.
for_all_elements :: proc(state: ^State, after, before: Value, write: ^Write, path: []Step, is_here: bool, is_other: Term) {
	related :: proc(path_of_state: Term, after, before: Value, write: ^Write, path: []Step, here: Term) -> Term {
		if before.kind != .Record && !has_slices_of(before.type, write.slice.type.element) {
			// rows[y].numbers[1] = x in a loop is a write to an element of an element too.
			return equal(stored(after.type, after), stored(before.type, before)) if !write.is_any || !has_inside(before.type, {.Array}) || before.kind == .Slice else true_formula
		}
		if before.kind == .Slice && !has_slices_of(before.type.element, write.slice.type.element) {
			stays := or(here if len(path) == 0 else false_formula, is_apart_from_write(path_of_state, write, before))
			return and(and(equal(after.len, before.len), equal(after.memory, before.memory)), implies(stays, equal(after.ast, before.ast)))
		}
		if before.kind != .Record || is_map(before) do return true_formula
		all := true_formula
		for _, i in before.record.fields {
			is_inside := len(path) > 0 && path[0].index == nil && path[0].field == i
			all = and(all, related(path_of_state, get_field(after, i), get_field(before, i), write, path[1:] if is_inside else nil, here if is_inside else false_formula))
		}
		return all
	}
	k := fresh_constant("k", int_sort)
	new, old := element_of(after, k), element_of(before, k)
	here := equal(k, path[0].index) if is_here && len(path) > 0 && path[0].index != nil else false_formula
	relation := related(state.path, new, old, write, path[1:] if here != false_formula else nil, here)
	if relation == true_formula do return
	relation = implies(is_other, relation)
	assume(state, for_all({k}, element_pattern(after, k), relation))
	if patterns := element_pattern(before, k); patterns != nil do assume(state, for_all({k}, patterns, relation))
}

name_of_place :: proc(env: []Binding, place: Place) -> string {
	if place.variable < 0 do return "another slice"
	name, value := env[place.variable].name, env[place.variable].value
	for step in place.path {
		if step.index == nil do name = fmt.aprintf("%s.%s", name, value.record.fields[step.field].name)
		value = after_step(value, step)
	}
	return name
}

// The slice that an element belongs to, if this is a place in one: s.items for s.items[i].x
slice_with :: proc(whole: Value, path: []Step) -> (slice: Value, at: int) {
	value := whole
	at = -1
	for step, i in path {
		if value.kind == .Slice && step.index != nil do slice, at = value, i
		value = after_step(value, step)
	}
	return
}

// Everything new may be written, and what the changed parameters had at the beginning.
may_be_written :: proc(slice: Value) -> (allowed: Term) {
	allowed = is_new_memory(slice.memory)
	for other in verifier.memories.changed do allowed = or(allowed, equal(slice.memory, other))
	return
}

must_be_ours :: proc(state: ^State, slice: Value, line: int) {
	memories := &verifier.memories
	if slice.memory == int_const(IN_ARRAYS) do return // whoever has the array can write to it
	for other in memories.changed do if other == slice.memory do return
	if verifier.memories.ours[whole_of(slice.memory)] do return
	is_new := is_new_memory(slice.memory)
	if is_known_here(state.path, is_new) do return
	learn_memory(slice)
	allowed, known := may_be_written(slice), or(or(is_new, equal(slice.len, int_const(0))), equal(slice.memory, int_const(IN_ARRAYS))) // one that is missing here would prove anything
	for other in memories.all do known = or(known, equal(slice.memory, other))
	are_all := true
	for param in verifier.theorem.params do are_all &&= !has_inner_slices(param.type) || param.type.kind == .Record
	if are_all do assume(state, known)
	if slice.memory == int_const(GIVEN_BACK) do has_to_hold(state, false_formula, line, "the memory that is written or given back here was given back before")
	has_to_hold(state, allowed, line, "this writes to memory that isn't new, and no parameter that is changed here had it at the beginning")
}

// For every change of elements in the code. 'whole' is what the variable had before it.
elements_change :: proc(state: ^State, whole: Value, place: Place, pos: tokenizer.Pos, is_all := false, is_given_back := false) -> (ok: bool) {
	slice, at := slice_with(whole, place.path)
	if is_all do if there := value_of_target(whole, place.path); there.kind == .Slice do slice, at = there, len(place.path)
	if at < 0 || state.env[place.variable].ghost_type != nil do return true
	if is_too_deep(whole, place.path[:at]) do return unsupported(pos, "writing to a slice in an element of an element")
	write := Write{slice = slice, at = {variable = place.variable, path = place.path[:at]}, is_given_back = is_given_back, line = pos.line}
	if at > 0 || state.env[place.variable].name == SHARED do must_be_ours(state, slice, pos.line)
	note_write_everywhere(state, &write)
	return true
}

// Only one index leads to the slice.
is_too_deep :: proc(whole: Value, path: []Step) -> bool {
	count := 0
	for step in path do count += int(step.index != nil) + int(step.is_key)
	return count > 1
}

// The same for a call: what it may write of its arguments. 'args' are the values as the clauses of the callee see them.
call_changes :: proc(state: ^State, call: ^ast.Call_Expr, args: []Binding, places: []Maybe(Place), callee: ^Theorem) -> (ok: bool) {
	Found :: struct { using own: Own_Slice, param: int, at: Place, how: bit_set[Change] }
	all: [dynamic]Found
	is_any := false // s.items = t.items and then s.items[0] = 1 in there writes to what t had
	for param, i in callee.params do if callee.changed[param.name] && has_inside(param.type, {.Slice}) {
		place, is_variable := places[i].?
		if !is_variable do place, is_variable = place_of(call.args[i], state)
		if !is_variable do place.variable = -1
		found: [dynamic]Own_Slice
		its := writes_only_fields(callee, i)
		if !own_slices(args[i].value, &found) && param.type.kind != .Slice && callee.changes == nil do return unsupported(call.pos, "calling '%s', which could write to slices in something else in '%s',", callee.name, param.name)
		for one in found {
			how: bit_set[Change]
			if param.type.kind == .Slice do how = {.Elements, .Length} if callee.resized[param.name] else {.Elements}
			else do how = written_in(its^, args[i].value.record, one.path[0].field, param.name) if its != nil else {.Elements, .Length, .All}
			if callee.only_elements[param.name] do how -= {.All}
			is_any ||= how & {.Elements, .Length} != {} && .All in how
			append(&all, Found{one, i, {variable = place.variable, path = slice.concatenate([][]Step{place.path, one.path})}, how})
		}
	}
	for param, i in callee.params do if callee.changed[param.name] && has_inside(param.type, {.Slice}) {
		place, is_variable := places[i].?
		if !is_variable do place, is_variable = place_of(call.args[i], state)
		if !is_variable do place.variable = -1
		changes := callee.changes^ if callee.changes != nil else Changes{}
		if callee.changes == nil do changes.is_whole[param.name], changes.replaced[param.name], changes.deep[param.name] = true, true, true
		for table in tables_written(args[i].value, param.name, changes) {
			if !are_ours(state.path, table.value) do return unsupported(call.pos, "calling '%s', which writes to slices in '%s' that aren't new and don't belong to a parameter that is changed here,", callee.name, param.name)
			for element in table.elements {
				write := Write{slice = {type = element}, tables = table.values if !is_any else nil, is_any = true, at = {variable = place.variable, path = slice.concatenate([][]Step{place.path, table.path})}, line = call.pos.line}
				note_write_everywhere(state, &write)
				write.at = {variable = i, path = table.path}
				note_write(state, args, &write)
			}
		}
	}
	for one in all do if is_any || one.how & {.Elements, .Length} != {} {
		if is_too_deep({}, one.at.path) do return unsupported(call.pos, "writing to a slice in an element of an element")
		write := Write{slice = one.slice, at = one.at, is_given_back = .Length in one.how || is_any && one.slice.type.is_dynamic, line = call.pos.line}
		if one.at.variable < 0 || len(one.at.path) > 0 || state.env[one.at.variable].name == SHARED do must_be_ours(state, one.slice, call.pos.line)
		note_write_everywhere(state, &write)
		write.at = {variable = one.param, path = one.path}
		note_write(state, args, &write)
	}
	return true
}

// What has slices in its elements that somebody writes to
Table :: struct {
	value: Value,
	path: []Step,
	elements: []^Type,
	values: []Value, // the ones that have the slices, if no other slice got into it
}

tables_written :: proc(value: Value, name: string, changes: Changes) -> []Table {
	found: [dynamic]Table
	add :: proc(found: ^[dynamic]Table, value: Value, name: string, path: []Step, changes: Changes, is_all: bool) {
		if value.type == nil || !has_inside(value.type, {.Slice}) do return
		if value.kind == .Record && !is_map(value) {
			for field, i in value.record.fields {
				how := written_in(changes, value.record, i, name) if len(path) == 0 && !is_all else {.Elements, .Length, .All}
				if how != {} do add(found, get_field(value, i), fmt.tprintf("%s.%s", name, field.name), slice.concatenate([][]Step{path, {{field = i}}}), changes, is_all || how != {.Elements})
			}
			return
		}
		if value.kind == .Slice && !has_inside(value.type.element, {.Slice}) || !is_all && !changes.deep[name] do return
		elements, seen: [dynamic]^Type
		append(&seen, value.type.element if value.kind == .Slice || value.kind == .Array else value.type)
		for i := 0; i < len(seen); i += 1 {
			if seen[i].kind == .Slice do append(&elements, seen[i])
			if seen[i].record != nil do for field in seen[i].record.fields do add_once(&seen, field.type)
			if seen[i].element != nil && seen[i].kind != .Procedure do add_once(&seen, seen[i].element)
		}
		append(found, Table{value, path, elements[:], slice.clone([]Value{value}) if !is_all && !changes.replaced[name] else nil})
	}
	is_all := (changes.by_another_name[name] || changes.through[name] || changes.is_whole[name]) && value.kind != .Slice && value.kind != .Array
	add(&found, value, name, nil, changes, is_all)
	return found[:]
}

// Only elements of its slices are written, and nothing else in it.
only_deep :: proc(changes: Changes, name: string, value: Value) -> bool {
	return changes.deep[name] && !changes.replaced[name] && !changes.lengths[name] && !changes.longer[name] && !changes.fields[name] && (value.kind == .Slice || value.kind == .Array) && has_inside(value.type.element, {.Slice})
}

// For rows[y][x] = v in a loop over x: the rows that it writes to, if they are the same in each round.
rows_written_in :: proc(loop: Loop, changes: Changes, name: string, state: ^State) -> (rows: []Value, are_known: bool) {
	MOST :: 4
	be_quiet()
	table := lookup(state.env[:], name)
	position := lookup_position(state.env[:], name)
	own := names_inside(loop) or_return
	found: [dynamic]Value
	// Which row 'target' is a part of. It is nil if it has nothing to do with the table.
	row_of :: proc(target: ^ast.Expr, loop: Loop, changes: Changes, name: string, position: int, own: map[string]bool, state: ^State) -> (row: Term, are_known: bool) {
		target, index := strip_parens(target), (^ast.Index_Expr)(nil)
		for {
			#partial switch e in target.derived_expr {
			case ^ast.Index_Expr:    target, index = strip_parens(e.expr), e; continue
			case ^ast.Slice_Expr:    target = strip_parens(e.expr); continue
			case ^ast.Selector_Expr: target, index = strip_parens(e.expr), nil; continue
			case ^ast.Deref_Expr:    target, index = strip_parens(e.expr), nil; continue
			}
			break
		}
		root := plain_name(target)
		if root == "" do return
		if root == name {
			if index == nil || !stays_the_same(index.index, changes) do return
			for ident in find_all(index.index, ^ast.Ident) do if own[ident.name] do return
			value := evaluate(index.index, state) or_return
			return value.ast, value.kind == .Int
		}
		known := lookup(state.env[:], "#elements" if loop.is_reference && root == loop.element else root)
		if known != nil && (!own[root] || loop.is_reference && root == loop.element) && !changes.lengths[root if !own[root] else ""] {
			if place, is_place := known.value.special.(^Place); is_place {
				if place.variable != position do return nil, true
				return place.path[0].index if len(place.path) > 0 else nil, len(place.path) > 0 && place.path[0].index != nil
			}
			if known.value.kind == .Slice && known.value.memory != nil do return nil, true // row in 'for row in rows' is a slice of its own here
		}
		return nil, !leads_to_name(root, name, 0)
	}
	leads_to_name :: proc(name, to: string, depth: int) -> bool {
		if depth > 10 do return true
		for other in other_names(verifier.theorem.lit) do if other.name == name && (other.of == to || leads_to_name(other.of, to, depth + 1)) do return true
		return false
	}
	targets: [dynamic]^ast.Expr
	for part in ([]^ast.Node{loop.condition, loop.post, loop.body}) do if part != nil do for node in nodes_in(part) do #partial switch n in node.derived {
	case ^ast.Assign_Stmt: append(&targets, ..n.lhs)
	case ^ast.Using_Stmt: return
	case ^ast.Call_Expr:
		its: Changes
		find_changes(&its, n, follows = false)
		for arg in n.args do if root := root_name(arg); root != "" && (its.names[root] || its.elements[root]) {
			if _, is_address := strip_parens(arg).derived_expr.(^ast.Unary_Expr); is_address do return
			append(&targets, arg)
		}
	}
	for target in targets do if row := row_of(target, loop, changes, name, position, own, state) or_return; row != nil {
		is_new := true
		value := element_of(table.value, row)
		for other in found do is_new &&= other.ast != value.ast
		if is_new do append(&found, value)
	}
	return found[:], len(found) <= MOST
}

// The same for a loop: 'entry' is what was there before it.
loop_changes :: proc(state: ^State, entry: []Binding, loop: Loop, changes: Changes) {
	line := loop.statement.pos.line
	before := State{env = slice.clone_to_dynamic(entry), path = state.path}
	for binding, i in entry do if binding.value.type != nil && binding.ghost_type == nil && (changes.names[binding.name] || changes.elements[binding.name] || changes.through[binding.name] || changes.behind[i]) {
		if _, is_place := binding.value.special.(^Place); is_place do continue
		found: [dynamic]Own_Slice
		_ = own_slices(binding.value, &found)
		for table in tables_written(binding.value, binding.name, changes) {
			table := table
			if len(table.path) == 0 && only_deep(changes, binding.name, binding.value) && lookup_position(entry, binding.name) == i {
				if rows, are_known := rows_written_in(loop, changes, binding.name, &before); are_known {
					if len(rows) == 0 do continue // it is written by another name, which knows more about it
					table.values = rows
				}
			}
			for element in table.elements {
				write := Write{slice = {type = element}, tables = table.values, is_any = true, at = {variable = i, path = table.path}, line = line}
				note_write_everywhere(state, &write)
			}
		}
		for one in found {
			how := bit_set[Change]{.Elements, .Length, .All}
			if len(one.path) == 0 do how = ({.Elements} if changes.elements[binding.name] || changes.through[binding.name] else {}) + ({.Length} if changes.resized[binding.name] else {.All} if changes.lengths[binding.name] else {})
			else if !changes.is_whole[binding.name] do how = written_in(changes, binding.value.record, one.path[0].field, binding.name)
			if how & {.Elements, .Length} == {} do continue
			write := Write{slice = one.slice, at = {variable = i, path = one.path}, is_given_back = .Length in how && one.slice.type.is_dynamic, line = line}
			if .All in how do write.slice.memory = nil // it can be any other one by then
			note_write_everywhere(state, &write)
		}
	}
}

// What isn't written in a loop but could share memory with something that is, and where the slices in a table come from
Memory_Guess :: struct {
	kind: enum { None, Stays, New, Apart, Ours },
	at: Place,
	before: Term, // the number of the last memory before the loop
}

guess_memory :: proc(g: ^Guesses) {
	if !verifier.memories.are_counted || g.state.memory == nil do return
	add :: proc(g: ^Guesses, guess: Memory_Guess, text: string) {
		append(&g.found, Loop_Candidate{candidate = add_candidate(text, g.line), memory = guess})
	}
	after := fork(g.state, true_formula)
	checks := len(verifier.checks)
	loop_changes(&after, g.state.env[:], g.loop, g.changes)
	resize(&verifier.checks, checks)
	for binding, i in g.state.env {
		if _, is_place := binding.value.special.(^Place); is_place || binding.value.type == nil || !has_inside(binding.value.type, {.Slice}) do continue
		name := binding.name if binding.name != SHARED else "the shared slice"
		is_changed := g.changes.names[binding.name] || g.changes.elements[binding.name] || g.changes.through[binding.name] || g.changes.behind[i]
		if !is_changed && after.env[i].value.ast != binding.value.ast do add(g, {kind = .Stays, at = {variable = i}}, fmt.tprintf("%s stays what it was before the loop", name))
		if !is_changed do continue
		// What the loop gives other memory to, like append(&b.items, x), may still be written in the next round.
		own: [dynamic]Own_Slice
		if len(verifier.memories.changed) > 0 do _ = own_slices(binding.value, &own)
		for one in own do if one.slice.memory != nil {
			how := written_in(g.changes, binding.value.record, one.path[0].field, binding.name) if len(one.path) > 0 && !g.changes.is_whole[binding.name] else {.Length} if len(one.path) > 0 || g.changes.lengths[binding.name] else {}
			if how & {.Length, .All} != {} do add(g, {kind = .Ours, at = {variable = i, path = one.path}}, fmt.tprintf("the memory of %s is new, or a changed parameter had it", name_of_place(g.state.env[:], {variable = i, path = one.path})))
		}
		if binding.value.kind == .Record && !is_map(binding.value) && !g.changes.is_whole[binding.name] do for field, j in binding.value.record.fields {
			if written_in(g.changes, binding.value.record, j, binding.name) != {} || get_field(after.env[i].value, j).ast == get_field(binding.value, j).ast do continue
			add(g, {kind = .Stays, at = {variable = i, path = slice.clone([]Step{{field = j}})}}, fmt.tprintf("%s.%s stays what it was before the loop", name, field.name))
		}
		for table in tables_of(binding.value, g.changes.is_whole[binding.name], binding.name, g.changes) {
			add(g, {kind = .New, at = {variable = i, path = table.path}}, fmt.tprintf("the slices in %s are new", name))
			add(g, {kind = .Apart, at = {variable = i, path = table.path}}, fmt.tprintf("no two slices in %s share memory", name))
		}
	}
	// The ones that get an element with a slice in the loop
	tables_of :: proc(value: Value, is_whole: bool, name: string, changes: Changes) -> []Table {
		found: [dynamic]Table
		is_table :: proc(value: Value) -> bool { return (value.kind == .Slice || value.kind == .Array) && has_inside(value.type.element, {.Slice}) }
		if is_table(value) && (changes.replaced[name] || changes.lengths[name]) do append(&found, Table{value = value})
		if value.kind == .Record && !is_map(value) do for field, i in value.record.fields {
			its := get_field(value, i)
			if is_table(its) && (is_whole || changes.replaced[fmt.tprintf("%s.%s", name, field.name)] || written_in(changes, value.record, i, name) & {.Length, .All} != {}) do append(&found, Table{value = its, path = slice.clone([]Step{{field = i}})})
		}
		return found[:]
	}
}

is_the_same :: proc(a, b: Value) -> Term {
	if a.ast == b.ast do return true_formula
	if a.kind == .Record && !is_map(a) && has_inside(a.type, {.Slice}) {
		all := true_formula
		for _, i in a.record.fields do all = and(all, is_the_same(get_field(a, i), get_field(b, i)))
		return all
	}
	if a.kind != .Slice do return equal(stored(a.type, a), stored(b.type, b))
	is_memory := equal(a.memory, b.memory) if a.memory != nil && b.memory != nil else true_formula
	if !has_inside(a.type.element, {.Slice}) do return and(and(equal(a.len, b.len), is_memory), equal(a.ast, b.ast))
	k := fresh_constant("k", int_sort)
	same := is_the_same(element_of(a, k), element_of(b, k))
	return and(equal(a.len, b.len), for_all({k}, slice.concatenate([][]^z3.Pattern{element_pattern(a, k), element_pattern(b, k)}), implies(is_index(k, a.len), same)))
}

about_memory :: proc(guess: Memory_Guess, env, entry: []Binding) -> (condition: Term, ok: bool) {
	value, before := value_of_target(env[guess.at.variable].value, guess.at.path), value_of_target(entry[guess.at.variable].value, guess.at.path)
	if is_gone(value) || is_gone(before) do return
	switch guess.kind {
	case .None:
	case .Stays: return is_the_same(value, before), true
	case .New:   return are_all_new(guess.before, value), true
	case .Apart: return are_all_apart(value), true
	case .Ours:  return may_be_written(value), value.memory != nil
	}
	return
}

note_write_everywhere :: proc(state: ^State, write: ^Write) {
	note_write(state, state.env[:], write)
	if state.result.type != nil do state.result = after_write(state, state.result, write, "result", nil, false) or_else state.result
}

// A slice literal is on the stack, so after the return it is gone.
is_gone_after_return :: proc(memory: Term, lit: ^ast.Proc_Lit) -> bool {
	memories := &verifier.memories
	if is_on_stack, is_known := memories.made[memory]; is_known do return is_on_stack
	if memory != nil && newest_in(memory) == int_const(0) || lit == nil do return false
	be_quiet()
	for literal in find_all(lit.body, ^ast.Comp_Lit) do if len(literal.elems) > 0 {
		if literal.type == nil do continue // the one around it has a type
		if type, ok := read_type(literal.type, literal.pos); !ok || type.kind == .Slice && !type.is_dynamic do return true
	}
	return false
}

// All slices that the caller gets, in the result and in what it gave. A dynamic array never has the memory of a literal: nothing makes one of a slice.
must_outlive_return :: proc(state: ^State, value: Value, line: int, what: string, its: ^Changes = nil) -> (ok: bool) {
	value := behind(value) if value.kind == .Pointer else value
	found: [dynamic]Own_Slice
	_ = own_slices(value, &found)
	for one in found do if !one.slice.type.is_dynamic && one.slice.len != int_const(0) && is_gone_after_return(one.slice.memory, verifier.theorem.lit) {
		return not_verified(line, "%s has a slice literal, and its memory is gone after the return. slice.clone() makes one that stays", what)
	}
	must_be_there(state, value, line, what, its)
	return true
}

// A caller knows what is deleted, so that is fine at the end.
must_be_there :: proc(state: ^State, value: Value, line: int, what: string, its: ^Changes = nil) {
	found: [dynamic]Own_Slice
	_ = own_slices(value, &found)
	for one in found do if its != nil && len(one.path) > 0 && fmt.tprintf("%s.%s", strings.trim(what, "'"), value.record.fields[one.path[0].field].name) in its.deleted do continue
	else if one.slice.memory != nil && slice.contains(subterms(one.slice.memory), int_const(GIVEN_BACK)) {
		has_to_hold(state, or(equal(one.slice.len, int_const(0)), not(equal(one.slice.memory, int_const(GIVEN_BACK)))), line, fmt.tprintf("%s points to memory that was given back", what))
	}
}
