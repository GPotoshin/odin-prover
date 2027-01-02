package main

import "core:fmt"
import "core:odin/ast"
import "z3"

/*
	add(result[:n], a[:n], b[i:][:n])

For Z3 a[low:high] is an array of its own, a!from(a, low), where the element k is a[low + k], also for the ones that aren't in the part.
When a procedure has changed a part of a slice then there is a new whole one:

	part' = a!from(a', low)

It can only have changed the elements in there: a!changed(a', a, low, high). Then sum(a', n) == sum(a, n) if n <= low, see frames.odin.

A clause can speak about a[low:high] where that isn't possible, and what is only true in one branch of the code is a term for Z3 in all of
them. If such a part had the length -3 then what is known about every slice would be wrong for it, and with that everything can be proved.
So an impossible part is empty:

	len(a[low:high])	high - low if 0 <= low && low <= high && high <= len(a) else 0

Most of the time the formula itself says that it is possible, and with_possible_parts() takes the case out.
*/

Part_Length :: struct { length, is_possible, calculated: Term }

Part_Functions :: struct {
	sort: ^z3.Sort,
	from: ^z3.Func_Decl, // (elements, low)
	changed: ^z3.Func_Decl, // (elements, before, low, high)
	copied: ^z3.Func_Decl, // (to, from, low in to, low in from, how many)
}

part_functions :: proc(sort: ^z3.Sort) -> ^Part_Functions {
	for &known in verifier.parts do if known.sort == sort do return &known
	name := fmt.tprintf("part%d", len(verifier.parts))
	append(&verifier.parts, Part_Functions {
		sort    = sort,
		from    = function(fmt.tprintf("%s!from", name), {sort, int_sort}, sort),
		changed = function(fmt.tprintf("%s!changed", name), {sort, sort, int_sort, int_sort}, bool_sort),
		copied  = function(fmt.tprintf("%s!copied", name), {sort, sort, int_sort, int_sort, int_sort}, sort),
	})
	return &verifier.parts[len(verifier.parts)-1]
}

elements_from :: proc(elements, low: Term) -> Term {
	low := simplified(low)
	if low == int_const(0) do return elements
	functions := part_functions(sort_in(elements))
	if is_app_of(elements, functions.from) do return elements_from(argument(elements, 0), add(argument(elements, 1), low))
	if is_operation(elements, z3.OP_STORE) && argument_count(elements) == 3 {
		return with_element(elements_from(argument(elements, 0), low), simplified(sub(argument(elements, 1), low)), argument(elements, 2))
	}
	part := apply(functions.from, elements, low)
	if verifier.is_small do for i in i64(0)..<SMALL_LENGTH {
		append(&verifier.marks, equal(element_at(part, int_const(i)), element_at(elements, add(low, int_const(i)))))
	}
	return part
}

Moved :: struct { elements, low: Term }

// a and 3 for a[3:], also if an element of it was written after that
without_low :: proc(elements: Term) -> Moved {
	for functions in verifier.parts do if is_app_of(elements, functions.from) do return {argument(elements, 0), argument(elements, 1)}
	if is_operation(elements, z3.OP_STORE) && argument_count(elements) == 3 {
		inner := without_low(argument(elements, 0))
		if inner.elements != argument(elements, 0) do return {with_element(inner.elements, moved_by(inner.low, argument(elements, 1)), argument(elements, 2)), inner.low}
	}
	return {elements, int_const(0)}
}

// The index in the whole one. The length of a part can have a case where it isn't possible.
moved_by :: proc(low, index: Term) -> Term {
	if is_operation(index, z3.OP_ITE) do return if_then_else(argument(index, 0), moved_by(low, argument(index, 1)), moved_by(low, argument(index, 2)))
	return simplified(add(low, index))
}

is_part :: proc(a: Term) -> bool { for functions in verifier.parts do if is_app_of(a, functions.from) do return true; return false }

is_changed_part :: proc(a: Term) -> bool { for functions in verifier.parts do if is_app_of(a, functions.changed) do return true; return false }

// 'known' is only for the parts of strings: every string is one, also in a branch that isn't taken. What is known about a pred of a slice is
// only right for a length that is one, wherever the slice stands.
part_of_slice :: proc(slice: Value, low, high: Term, known: Term = nil) -> Value {
	// A part of an impossible part is empty too, so a[i:][1:] has the length of a[i + 1:] and there is only one case.
	all, is_possible := slice.len, true_formula
	for one in verifier.part_lengths do if one.length == slice.len do all, is_possible = one.calculated, one.is_possible
	low, high := low if low != nil else int_const(0), high if high != nil else all
	part := slice
	part.ast = elements_from(slice.ast, low)
	if slice.kind == .Slice {
		bounds := learned_from(known) if known != nil else &Bounds{}
		for ends in ([3][2]Term{{int_const(0), low}, {low, high}, {high, all}}) do if ends[0] != ends[1] {
			is_possible = and(is_possible, bounded(bounds, at_most(ends[0], ends[1])).ast)
		}
		part.len = length_if(is_possible, simplified(sub(high, low)))
		before := slice.special.(Term) or_else int_const(0)
		part.special = simplified(add(before, low))
	}
	return part
}

// Also for a new slice, and after a pop() or an append()
length_if :: proc(is_possible, calculated: Term) -> Term {
	if is_possible == true_formula do return calculated
	length := if_then_else(is_possible, calculated, int_const(0))
	verifier.intervals[length] = {0, MOST_ELEMENTS}
	append(&verifier.part_lengths, Part_Length{length, is_possible, calculated})
	return length
}

// The length of a new slice or a part, if it's possible. For guesses.
calculated_length :: proc(length: Term) -> Term {
	swaps: Swaps
	for part in subterms(length) do if is_operation(part, z3.OP_ITE) do for one in verifier.part_lengths do if one.length == part {
		swap(&swaps, one.length, one.calculated)
		break
	}
	return swapped(length, swaps) if len(swaps.from) > 0 else length
}

// For several checks at once only what all of them say counts, because each term is there for all of them.
with_possible_parts :: proc(formula: Term) -> Term {
	if len(verifier.part_lengths) == 0 do return formula
	MOST :: 4 // a part of a part of a part
	formula := formula
	for _ in 0..<MOST {
		swaps: Swaps
		bounds := Bounds{has_facts = true, has_differences = true}
		for part in subterms(formula) do if is_operation(part, z3.OP_ITE) do for one in verifier.part_lengths do if one.length == part {
			if len(swaps.from) == 0 && len(bounds.known) == 0 && len(bounds.differences) == 0 do learn_from_all(&bounds, formula)
			if bounded(&bounds, one.is_possible).ast == true_formula do swap(&swaps, one.length, one.calculated)
			break
		}
		if len(swaps.from) == 0 do break
		formula = and(swapped(formula, swaps), all_of(bounds.needed[:]))
	}
	return formula
}

is_sure :: proc(bounds: ^Bounds, condition: Term) -> bool { return bounded(bounds if bounds != nil else &Bounds{}, condition).ast == true_formula }

learned_from :: proc(known: Term) -> ^Bounds {
	if known == nil do return nil
	if known not_in verifier.learned {
		verifier.learned[known] = new_clone(Bounds{has_facts = true, has_differences = true})
		learn_from_all(verifier.learned[known], known)
	}
	return verifier.learned[known]
}

// s != ""
isnt_empty :: proc(condition: Term) -> Term {
	if !is_operation(condition, z3.OP_NOT) || !is_operation(argument(condition, 0), z3.OP_EQ) || sort_in(argument(argument(condition, 0), 0)) != sort_of(type_string) do return nil
	empty, sides := (string_literal(`""`) or_else {}).ast, arguments(argument(condition, 0))
	return sides[1] if sides[0] == empty else sides[0] if sides[1] == empty else nil
}

learn_from_all :: proc(bounds: ^Bounds, formula: Term) {
	ways: [dynamic]Term
	split :: proc(ways: ^[dynamic]Term, formula: Term) {
		if is_operation(formula, z3.OP_OR) do for part in arguments(formula) do split(ways, part)
		else do append(ways, formula)
	}
	split(&ways, formula)
	_, common := common_conjuncts(ways[:])
	for _ in 0..<2 do for part in common {
		learn(bounds, part)
		if text := isnt_empty(part); text != nil do learn(bounds, at_most(int_const(1), bytes_of({type = type_string, ast = text}, bounds).len))
	}
}

change_part :: proc(state: ^State, slice: ^Value, part, changed: Value) {
	low, is_part := part.special.(Term)
	if !is_part {
		slice.ast = changed.ast
		return
	}
	before := slice.ast
	high := add(low, part.len)
	if low == int_const(0) do slice.ast = changed.ast
	else {
		slice.ast = fresh_constant("whole", sort_in(before))
		assume(state, equal(changed.ast, elements_from(slice.ast, low)))
		assume(state, is_valid(slice.type, slice^))
	}
	assume_same_outside(state, slice.ast, before, low, high)
}

assume_same_outside :: proc(state: ^State, after, before, low, high: Term) {
	if verifier.is_small do for i in i64(0)..<SMALL_LENGTH {
		k := int_const(i)
		assume(state, or(and(at_most(low, k), less(k, high)), equal(element_at(after, k), element_at(before, k))))
	} else do assume(state, apply(part_functions(sort_in(before)).changed, after, before, low, high))
}

checked_slice :: proc(e: ^ast.Slice_Expr, value: Value, state: ^State) -> (part: Value, ok: bool) {
	if e.low == nil && e.high == nil do return value, true
	low, high := int_const(0), value.len
	if e.low != nil do low = (evaluate_kind(e.low, state, .Int) or_return).ast
	if e.high != nil do high = (evaluate_kind(e.high, state, .Int) or_return).ast
	in_bounds := and(at_most(int_const(0), low), and(at_most(low, high), at_most(high, value.len)))
	has_to_hold(state, in_bounds, e.pos.line, fmt.tprintf("the bounds of %s aren't right", quoted(e)))
	return part_of_slice(value, low, high), true
}

// What is read from an array goes through int!(x), see as_int(). A slice that somebody copies to has nothing like that, so it gets these numbers.
with_fitting_elements :: proc(state: ^State, slice: Value) -> (fitting: Value) {
	if slice.kind != .Slice || !slice.is_loose || !has_numbers(slice.element) do return slice
	fitting = fresh(state, "elements", slice.type, slice.len)
	fitting.special = slice.special
	are_same :: proc(a, b: Value, k: Term) -> Term { return equal(element_at(a.ast, k), as_int({type = b.element, ast = element_at(b.ast, k)}).ast) }
	k := fresh_constant("k", int_sort)
	if verifier.is_small do for i in i64(0)..<SMALL_LENGTH do assume(state, are_same(fitting, slice, int_const(i)))
	else do assume(state, for_all({k}, {pattern(element_at(fitting.ast, k))}, are_same(fitting, slice, k)))
	return fitting
}

copy_elements :: proc(call: ^ast.Call_Expr, state: ^State) -> (count: Value, ok: bool) {
	if len(call.args) != 2 do return {}, unsupported(call.pos, "copy with this many arguments")
	to := evaluate(call.args[0], state) or_return
	from := evaluate(call.args[1], state) or_return
	from = with_fitting_elements(state, bytes_of(from) if from.kind == .String else from)
	if to.kind != .Slice || from.type != to.type do return {}, unsupported(call.pos, "copying this")
	if has_map(to.type.element) do return {}, unsupported(call.pos, "a copy of elements with a map in them (a change of one would be a change of the other too)")
	place, is_variable := place_of(call.args[0], state)
	if !is_variable do return {}, unsupported(call.args[0].pos, "copying into something without a name")
	base := as_slice(value_of_target(state.env[place.variable].value, place.path))
	elements_change(state, state.env[place.variable].value, place, call.pos, is_all = true) or_return
	low := to.special.(Term) or_else int_const(0)
	source, source_low := from.ast, int_const(0)
	if functions := part_functions(sort_in(source)); is_app_of(source, functions.from) do source, source_low = argument(source, 0), argument(source, 1)
	count = length_value(simplified(if_then_else(less(from.len, to.len), from.len, to.len)))
	before, functions := base.ast, part_functions(sort_in(base.ast))
	base.ast = apply(functions.copied, before, source, low, source_low, count.ast)
	verifier.has_copies = true
	if verifier.is_small do for i in i64(0)..<SMALL_LENGTH do append(&verifier.marks, copied_element(base.ast, int_const(i)))
	else do assume(state, apply(functions.changed, base.ast, before, low, add(low, count.ast)))
	change_place(state, place, base, call.pos.line, {variable = place.variable, path = place.path, low = low, high = add(low, count.ast)})
	return count, true
}

copied_element :: proc(copied, k: Term) -> Term {
	to, from, low, source_low, count := argument(copied, 0), argument(copied, 1), argument(copied, 2), argument(copied, 3), argument(copied, 4)
	is_in_there := and(at_most(low, k), less(k, add(low, count)))
	return equal(element_at(copied, k), if_then_else(is_in_there, element_at(from, add(sub(k, low), source_low)), element_at(to, k)))
}

facts_about_parts :: proc() -> []Term {
	if verifier.parts_known == {len(verifier.parts), len(verifier.preds)} do return verifier.facts_about_parts[:]
	verifier.parts_known = {len(verifier.parts), len(verifier.preds)}
	facts := &verifier.facts_about_parts
	clear(facts)
	for part in verifier.parts {
		if verifier.is_small do continue
		a, b := fresh_constant("a", part.sort), fresh_constant("b", part.sort)
		i, j, k := fresh_constant("i", int_sort), fresh_constant("j", int_sort), fresh_constant("k", int_sort)
		of_a := apply(part.from, a, i)
		append(facts, for_all({a, i, k}, {pattern(element_at(of_a, k))}, equal(element_at(of_a, k), element_at(a, add(i, k)))))
		append(facts, for_all({a, i, k}, {pattern(of_a, element_at(a, k))}, equal(element_at(a, k), element_at(of_a, sub(k, i))), weight = 1)) // or else a = a[i:] with i = 0 goes on with k - i - i - i ...
		append(facts, for_all({a, i, j}, {pattern(apply(part.from, of_a, j))}, equal(apply(part.from, of_a, j), apply(part.from, a, add(i, j)))))
		append(facts, for_all({a, i}, {pattern(of_a)}, implies(equal(i, int_const(0)), equal(of_a, a))))
		if verifier.has_copies {
			copied := apply(part.copied, a, b, i, j, fresh_constant("n", int_sort))
			append(facts, for_all({a, b, i, j, argument(copied, 4), k}, {pattern(element_at(copied, k))}, copied_element(copied, k)))
		}
		is_changed := apply(part.changed, a, b, i, j)
		append(facts, for_all({a, b, i, j, k}, {pattern(is_changed, element_at(a, k))}, implies(is_changed, or(and(at_most(i, k), less(k, j)), equal(element_at(a, k), element_at(b, k))))))
		for pred in verifier.preds do for frame in pred.frames do if sort_of(pred.param_types[frame.array]) == part.sort {
			for declaration in versions_of(pred) {
				args := make([]Term, len(pred.param_types))
				for &arg, n in args do arg = a if n == frame.array else fresh_constant("x", sort_of(pred.param_types[n]))
				variables: [dynamic]Term
				append(&variables, ..args)
				append(&variables, b, i, j)
				after, limit := apply(declaration, ..args), args[frame.limit]
				limits := limits_of(type_int)
				is_outside := and(at_most(limit, i), less(big_number(limits.low + MOST_STEPS), limit)) if frame.is_before else and(at_most(j, limit), less(limit, big_number(limits.high - MOST_STEPS)))
				args[frame.array] = b
				append(facts, for_all(variables[:], {pattern(is_changed, after)}, implies(and(is_changed, is_outside), equal(after, apply(declaration, ..args)))))
			}
		}
	}
	return facts[:]
}
