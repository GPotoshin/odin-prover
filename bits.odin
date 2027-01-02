package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"
import "z3"

/*
Bit sets, and integers of some size. A bit set is a row of bits for Z3. An u8 is one too, but only if the theorem needs that, see
with_bits_only(): Z3 is good at numbers and at bits, but not at 'int(x) + int(y) < z' with both. Everything about single bits is
written out, see is_expanded(), so that no forall is left.
*/

Hard_Parts :: struct {
	using order: Word_Order,
	hidden_preds: map[string]Hidden_Pred,
	hard_functions: [dynamic]^z3.Func_Decl,
	hard_results, hard_facts, product_facts: [dynamic]Term,
	converted: map[Term]Value,
	unsigned_numbers: map[Term]Term,
	runs_in_tables: map[Term][]Table_Run, // see element_in_table()
	left_shifts: map[Term][2]Term, // value and distance before abstraction
	remainder_divisors: map[Term]Term,
	word_maxima: map[Term]u64, // unconditional bounds on unsigned bit patterns
	intervals: map[Term]Interval,
	part_lengths: [dynamic]Part_Length,
	learned: map[Term]^Bounds,
	has_bits, needs_bits, is_revealing: bool,
}

with_bits_only :: proc() -> bool {
	verifier.needs_bits ||= !verifier.has_bits
	return verifier.has_bits
}

known_bits :: proc(type: ^Type, n: u64) -> Term { return z3.mk_unsigned_int64(z3_context, n, sort_of(type)) }
bits_value :: proc(type: ^Type, a: Term) -> Value { return {type = type, ast = a} }

bit_at :: proc(bits: Term, i: int) -> Term {
	one := z3.mk_unsigned_int64(z3_context, 1, z3.mk_bv_sort(z3_context, 1))
	return equal(z3.mk_extract(z3_context, u32(i), u32(i), bits), one)
}

is_member_of :: proc(x, set: Value) -> (value: Value, ok: bool) {
	x := x
	if set.kind != .Bit_Set do return
	if set.enumeration != nil {
		x = coerce(x, type_of_enum(set.enumeration)) or_return
		found := false_formula
		for member, i in set.enumeration.members {
			element, _ := enum_value(set.enumeration, member)
			found = or(found, and(equal(x.ast, element.ast), bit_at(set.ast, int(set.enumeration.numbers[i]) - set.lowest)))
		}
		return bool_value(found), true
	}
	if x.kind != .Int do return
	if n, known := known_number(x.ast); known {
		if n < i64(set.lowest) || n >= i64(set.lowest + set.length) do return bool_value(false_formula), true
		return bool_value(bit_at(set.ast, int(n) - set.lowest)), true
	}
	return bool_value(is_in_bits(subtract_known(x.ast, i64(set.lowest)), set.ast, set.length)), true
}

// c in (a - b) << 1 is c - 1 in a && c - 1 not_in b, and nobody has to look at the bits for that. What is left is about sets without a
// calculation, and what their bits say about it is hidden first.
is_in_bits :: proc(x, set: Term, length: int) -> Term {
	in_range := and(at_most(int_const(0), x), less(x, int_const(i64(length))))
	n: u64
	if ast_kind(set) == .NUMERAL_AST && length <= 64 && z3.get_numeral_uint64(z3_context, set, &n) {
		if n == max(u64) >> uint(64 - length) do return in_range
		found := false_formula
		for i in 0..<length do if n >> uint(i) & 1 == 1 do found = or(found, equal(x, int_const(i64(i))))
		return found
	}
	parts: [dynamic]Term
	kind := function_kind(function_of(set)) if is_application(set) else z3.OP_UNINTERPRETED
	switch kind {
	case z3.OP_BAND, z3.OP_BOR:
		for i in 0..<argument_count(set) do append(&parts, is_in_bits(x, argument(set, i), length))
		all := parts[0]
		for part in parts[1:] do all = and(all, part) if kind == z3.OP_BAND else or(all, part)
		return all
	case z3.OP_BNOT: return and(in_range, not(is_in_bits(x, argument(set, 0), length)))
	case z3.OP_ITE:  return if_then_else(argument(set, 0), is_in_bits(x, argument(set, 1), length), is_in_bits(x, argument(set, 2), length))
	case z3.OP_BSHL, z3.OP_BLSHR:
		base, distance := argument(set, 0), argument(set, 1)
		if ast_kind(distance) == .NUMERAL_AST && z3.get_numeral_uint64(z3_context, distance, &n) && n < u64(length) {
			return and(in_range, is_in_bits(sub(x, int_const(i64(n))) if kind == z3.OP_BSHL else add(x, int_const(i64(n))), base, length))
		}
		if kind == z3.OP_BSHL && base == z3.mk_unsigned_int64(z3_context, 1, sort_in(set)) && is_operation(distance, z3.OP_INT2BV) {
			element := argument(distance, 0)
			return if_then_else(and(at_most(int_const(0), element), less(element, int_const(i64(length)))), equal(x, element), in_bits(x, set, length))
		}
	}
	return and(in_range, in_bits(x, set, length))
}

in_bits :: proc(x, set: Term, length: int) -> Term {
	hard := function(fmt.tprintf("in!%d", length), {int_sort, sort_in(set)}, bool_sort)
	if !slice.contains(verifier.hard_functions[:], hard) {
		found := false_formula
		for i in 0..<length do found = or(found, and(equal(z3.mk_bound(z3_context, 0, int_sort), int_const(i64(i))), bit_at(z3.mk_bound(z3_context, 1, sort_in(set)), i)))
		append(&verifier.hard_functions, hard)
		append(&verifier.hard_results, found)
	}
	app := apply(hard, x, set)
	append(&verifier.applied, app)
	return app
}

set_of :: proc(type: ^Type, elements: []Value) -> (set: Value, ok: bool) {
	set = bits_value(type, known_bits(type, 0))
	for element in elements {
		bit: Term
		one := known_bits(type, 1)
		if type.enumeration != nil {
			x := coerce(element, type_of_enum(type.enumeration)) or_return
			bit = known_bits(type, 0)
			for member, i in type.enumeration.members {
				value, _ := enum_value(type.enumeration, member)
				bit = if_then_else(equal(x.ast, value.ast), z3.mk_bvshl(z3_context, one, known_bits(type, u64(type.enumeration.numbers[i] - i64(type.lowest)))), bit)
			}
		} else {
			if element.kind != .Int do return
			bit = z3.mk_bvshl(z3_context, one, int_to_bits(subtract_known(element.ast, i64(type.lowest)), type))
		}
		set.ast = z3.mk_bvor(z3_context, set.ast, bit)
	}
	return set, true
}

subtract_known :: proc(a: Term, n: i64) -> Term {
	if n == 0 do return a
	if known, is_known := known_number(a); is_known do return int_const(known - n)
	return sub(a, int_const(n))
}

int_to_bits :: proc(a: Term, type: ^Type) -> Term {
	if n, known := known_integer(a); known && type.length <= 64 do return known_bits(type, u64(n) & (max(u64) >> uint(64 - type.length)))
	return z3.mk_int2bv(z3_context, u32(type.length), a)
}

bits_to_int :: proc(a: Term, is_signed: bool) -> Term {
	n: u64
	if ast_kind(a) == .NUMERAL_AST && z3.get_bv_sort_size(z3_context, sort_in(a)) <= 64 && z3.get_numeral_uint64(z3_context, a, &n) {
		unused := 64 - uint(z3.get_bv_sort_size(z3_context, sort_in(a)))
		return int_const(i64(n << unused) >> unused) if is_signed else z3.mk_unsigned_int64(z3_context, n, int_sort)
	}
	if is_operation(a, z3.OP_ITE) do return if_then_else(argument(a, 0), bits_to_int(argument(a, 1), is_signed), bits_to_int(argument(a, 2), is_signed))
	number := z3.mk_bv2int(z3_context, a, is_signed)
	if !is_signed do verifier.unsigned_numbers[number] = a
	else if z3.get_bv_sort_size(z3_context, sort_in(a)) == 128 do verifier.signed_words[number] = a
	return number
}

resize_bits :: proc(a: Term, from, to: int, is_signed := false) -> Term {
	if to > from {
		if is_signed do return z3.mk_sign_ext(z3_context, u32(to - from), a)
		wide := z3.mk_zero_ext(z3_context, u32(to - from), a)
		if from < 64 do verifier.word_maxima[wide] = (u64(1) << uint(from)) - 1
		return wide
	}
	if to < from {
		narrow := z3.mk_extract(z3_context, u32(to - 1), 0, a)
		// Taking the low bits can only decrease the unsigned value.
		if upper, ok := verifier.word_maxima[a]; ok do verifier.word_maxima[narrow] = upper
		return narrow
	}
	return a
}

// Only with real floats. There are many NaNs, so nobody knows which bits one has.
float_bits :: proc(value: Value, type: ^Type) -> (converted: Value, ok: bool) {
	if !verifier.is_ieee {
		verifier.needs_ieee = true
		return
	}
	is_from := is_float(value.type)
	float, row := value.type if is_from else type, type if is_from else value.type
	if is_float(row) || row.kind != .Sized || row.length != float.length || !with_bits_only() do return
	if !is_from do return {type = type, ast = z3.mk_fpa_to_fp_bv(z3_context, value.ast, sort_of(type))}, true
	return bits_value(type, if_then_else(ieee_nan(value.ast), fresh_constant("nan", sort_of(type)), z3.mk_fpa_to_ieee_bv(z3_context, value.ast))), true
}

count_bits :: proc(name: string, value: Value) -> (count: Value, ok: bool) {
	if value.kind != .Sized || !with_bits_only() do return
	size := value.length
	result: Term
	switch name {
	case "count_trailing_zeros":
		result = known_bits(value.type, u64(size))
		for i := size - 1; i >= 0; i -= 1 do result = if_then_else(bit_at(value.ast, i), known_bits(value.type, u64(i)), result)
	case "count_leading_zeros":
		result = known_bits(value.type, u64(size))
		for i in 0..<size do result = if_then_else(bit_at(value.ast, i), known_bits(value.type, u64(size - 1 - i)), result)
	case "count_ones":
		result = known_bits(value.type, 0)
		for i in 0..<size do result = z3.mk_bvadd(z3_context, result, resize_bits(z3.mk_extract(z3_context, u32(i), u32(i), value.ast), 1, size))
	case "byte_swap":
		for i := 0; i < size; i += 8 {
			byte := z3.mk_extract(z3_context, u32(i + 7), u32(i), value.ast)
			result = byte if i == 0 else z3.mk_concat(z3_context, result, byte)
		}
	case: return
	}
	return bits_value(value.type, result), true
}

// '&' of two int: x & 7 is x mod 8, also if x is negative. Everything else goes to the bits and back.
bits_of_numbers :: proc(op: tokenizer.Token_Kind, left, right: Value) -> (value: Value, ok: bool) {
	if left.unbounded || right.unbounded do return
	if op == .And do for sides in ([2][2]Value{{left, right}, {right, left}}) {
		mask := known_number(sides[1].ast) or_continue
		if mask < 0 || mask == max(i64) || (mask + 1) & mask != 0 do continue
		return with_interval(int_value(z3.mk_mod(z3_context, sides[0].ast, int_const(mask + 1))), {0, i128(mask)}), true
	}
	if !with_bits_only() do return // then it starts again with bits
	bits := type_of_sized(64, true)
	return convert_number(binary_bits(op, convert_number(left, bits) or_return, convert_number(right, bits) or_return) or_return, type_int)
}

binary_bits :: proc(op: tokenizer.Token_Kind, left, right: Value) -> (value: Value, ok: bool) {
	Operation :: proc "c" (ctx: ^z3.Context, a, b: Term) -> Term
	a, b := left.ast, right.ast
	operation: Operation
	if value, ok = same_or_not(op, equal(a, b)); ok do return
	// The high bit of a converted machine int is its sign. Avoid making
	// the solver reconstruct the link between all 64 bits and the int.
	if op == .And && left.kind == .Sized && left.length == 64 {
		if original, found := verifier.converted[a]; found && original.type == type_int && !original.unbounded && b == known_bits(left.type, 1 << 63) {
			return bits_value(left.type, if_then_else(less(original.ast, int_const(0)), b, known_bits(left.type, 0))), true
		}
	}
	#partial switch op {
	case .And:     operation = z3.mk_bvand
	case .Or:      operation = z3.mk_bvor
	case .Xor:     operation = z3.mk_bvxor
	case .And_Not: return bits_value(left.type, z3.mk_bvand(z3_context, a, z3.mk_bvnot(z3_context, b))), true
	}
	if operation == nil && left.kind == .Bit_Set {
		is_subset := equal(z3.mk_bvand(z3_context, a, b), a)
		contains := equal(z3.mk_bvand(z3_context, a, b), b)
		#partial switch op {
		case .Add: operation = z3.mk_bvor
		case .Sub: return binary_bits(.And_Not, left, right)
		case .Lt_Eq: return bool_value(is_subset), true
		case .Gt_Eq: return bool_value(contains), true
		case .Lt: return bool_value(and(is_subset, not(equal(a, b)))), true
		case .Gt: return bool_value(and(contains, not(equal(a, b)))), true
		}
	}
	if operation == nil && left.kind == .Sized do #partial switch op {
	case .Add: operation = z3.mk_bvadd
	case .Sub: operation = z3.mk_bvsub
	case .Mul: operation = z3.mk_bvmul
	case .Quo: operation = z3.mk_bvsdiv if left.is_signed else z3.mk_bvudiv
	case .Mod, .Mod_Mod:
		// Expanding a wide division into gates can dominate a proof that
		// only needs the remainder bound. The full attempt uses bvurem.
		if left.length > 64 && !left.is_signed && !verifier.is_revealing && !verifier.is_small {
			r := hidden(op, left, right)
			verifier.remainder_divisors[r] = b
			return bits_value(left.type, r), true
		}
		operation = (z3.mk_bvsrem if op == .Mod else z3.mk_bvsmod) if left.is_signed else z3.mk_bvurem
	case .Shl: operation = z3.mk_bvshl
	case .Shr: operation = z3.mk_bvashr if left.is_signed else z3.mk_bvlshr
	case .Lt, .Lt_Eq, .Gt, .Gt_Eq:
		// An unsigned remainder is strictly below its divisor exactly
		// when the divisor is nonzero. Division checks remain separate.
		if !left.is_signed && op == .Lt && verifier.remainder_divisors[a] == b do return bool_value(not(equal(b, known_bits(left.type, 0)))), true
		if !left.is_signed && (op == .Lt || op == .Lt_Eq) && is_number(b) {
			limit: u64
			if upper, bounded := verifier.word_maxima[a]; bounded && z3.get_numeral_uint64(z3_context, b, &limit) {
				if upper < limit || op == .Lt_Eq && upper == limit do return bool_value(true_formula), true
			}
		}
		if left.is_signed && left.length == 128 do verifier.compares_signed_words = true
		less_than: Operation = z3.mk_bvslt if left.is_signed else z3.mk_bvult
		return bool_value(less_than(z3_context, a, b) if op == .Lt else less_than(z3_context, b, a) if op == .Gt else not(less_than(z3_context, b, a)) if op == .Lt_Eq else not(less_than(z3_context, a, b))), true
	}
	if operation == nil do return
	term := operation(z3_context, a, b)
	// A widening multiply often only needs a bound on the high half.
	// Use a checked product here, leaving the full term for other goals.
	if op == .Mul && !left.is_signed {
		x, has_x := verifier.word_maxima[a]
		y, has_y := verifier.word_maxima[b]
		if has_x && has_y && (y == 0 || x <= max(u64) / y) do verifier.word_maxima[term] = x * y
	}
	return bits_value(left.type, term), true
}

PRODUCT :: "Mul!Zahl!Zahl"
WRAPPED_PRODUCT :: "Mul!Int!Int" // in the code, where it can overflow

hidden :: proc(op: tokenizer.Token_Kind, left, right: Value) -> Term {
	x, y := left, right
	name_of :: proc(value: Value) -> string {
		if value.kind == .Int do return "Zahl" if value.unbounded else "Int"
		if value.kind == .Unknown do return fmt.tprintf("Unknown %s", value.unknown.name)
		return fmt.tprintf("%v%d%s", value.kind, value.length, "" if value.is_signed else "u")
	}
	sort_of_left, sort_of_right := sort_in(x.ast), sort_in(y.ast)
	hard := function(fmt.tprintf("%v!%s!%s", op, name_of(x), name_of(y)), {sort_of_left, sort_of_right}, sort_of_left)
	if !slice.contains(verifier.hard_functions[:], hard) {
		before := begin_revealing()
		defer end_revealing(before)
		x.ast, y.ast = z3.mk_bound(z3_context, 0, sort_of_left), z3.mk_bound(z3_context, 1, sort_of_right)
		real, _ := binary(op, x, y)
		append(&verifier.hard_functions, hard)
		if (op == .Mod || op == .Mod_Mod) && is_bits(left.type) && !left.is_signed {
			a, b := fresh_constant("a", sort_of_left), fresh_constant("b", sort_of_right)
			r := apply(hard, a, b)
			bound := implies(not(equal(b, known_bits(left.type, 0))), z3.mk_bvult(z3_context, r, b))
			small := implies(z3.mk_bvult(z3_context, a, b), equal(r, a))
			append(&verifier.hard_facts, for_all({a, b}, {pattern(r)}, and(bound, small)))
		} else if op == .Quo || op == .Mod || op == .Mod_Mod do add_facts_of_division(hard, op == .Quo)
		append(&verifier.hard_results, real.ast)
		if op == .Mul && left.kind == .Int && left.unbounded do add_facts_of_products(hard)
		if op == .Mul && left.kind == .Int && !left.unbounded { // most products fit, and then it is the exact one
			a, b := fresh_constant("x", int_sort), fresh_constant("y", int_sort)
			exact := hidden(.Mul, {type = left.type, ast = a, unbounded = true}, {type = left.type, ast = b, unbounded = true})
			wrapped := apply(hard, a, b)
			append(&verifier.hard_facts, for_all({a, b}, {pattern(wrapped)}, implies(is_between(exact, limits_inside(left.type)), equal(wrapped, exact))))
		}
	}
	return apply(hard, left.ast, right.ast)
}

// What is known about 'bound variable 0' isn't true for the one of another function.
begin_revealing :: proc() -> (before: map[Term]Interval) {
	before = verifier.intervals
	verifier.intervals, verifier.is_revealing = {}, true
	return
}
end_revealing :: proc(before: map[Term]Interval) { verifier.intervals, verifier.is_revealing = before, false }

Hidden_Pred :: struct {
	function: ^z3.Func_Decl,
	value: Value,
	interval: Interval,
}

// An empty value means to expand the body at the call. A failed evaluation
// must reach the caller even if the arguments there are all constants.
hidden_pred :: proc(pred: ^Pred, params: []Binding, scope: ^Scope) -> (value: Value, ok: bool) {
	about_products, about_numbers := has_forall_about_products(pred), is_question_about_numbers(pred, params)
	if verifier.is_revealing || verifier.is_small || verifier.is_guarded || pred.is_constant || pred.has_variables do return {}, true
	if !about_products && !about_numbers && !is_simple(pred) do return {}, true
	name := strings.builder_make()
	fmt.sbprintf(&name, "%s!%d", pred.name, number_of(pred))
	args: [dynamic]Term
	sorts: [dynamic]^z3.Sort
	add_argument :: proc(args, names: ^[dynamic]Term, sorts: ^[dynamic]^z3.Sort, ast: ^Term) {
		append(args, ast^)
		append(sorts, sort_in(ast^))
		ast^ = fresh_constant("argument", sorts[len(sorts)-1])
		append(names, ast^)
	}
	names: [dynamic]Term
	bound := slice.clone(params)
	for &param in bound {
		#partial switch param.value.kind {
		case .Int, .Sized, .Bool, .Enum, .Record, .Slice:
		case: return {}, true
		}
		add_argument(&args, &names, &sorts, &param.value.ast)
		if param.value.kind == .Slice do add_argument(&args, &names, &sorts, &param.value.len)
		fmt.sbprintf(&name, "!%d%s", number_of(param.value.type), "!" if param.value.unbounded else "")
	}
	key := strings.to_string(name)
	if key not_in verifier.hidden_preds {
		before := begin_revealing()
		defer end_revealing(before)
		inner := Scope{theorem = scope.theorem, env = bound, pred = pred, outer = scope, known = scope.known}
		verifier.hidden_preds[key] = {}
		real := evaluate_node(pred.body, &inner) or_return
		places := make([]Term, len(names))
		for &place, i in places do place = z3.mk_bound(z3_context, u32(i), sorts[i])
		real.ast = z3.substitute(z3_context, real.ast, u32(len(names)), raw_data(names), raw_data(places))
		is_big := about_products || about_numbers || (size_of_pred(pred) >= BIG_PRED if real.kind == .Int else real.kind == .Record && len(subterms(real.ast)) >= BIG_PRED)
		if !is_big do return {}, true
		hard := function(key, sorts[:], sort_in(real.ast))
		append(&verifier.hard_functions, hard)
		append(&verifier.hard_results, real.ast)
		verifier.hidden_preds[key] = Hidden_Pred{hard, real, interval_of(real) if real.kind == .Int else ANYTHING}
		if about_numbers {
			verifier.is_revealing, verifier.questions[hard] = false, true
			definition := evaluate_node(pred.body, &inner) or_return
			all := apply(hard, ..names[:])
			append(&verifier.hard_facts, for_all(names[:], {pattern(all)}, equal(all, definition.ast)))
		}
	}
	hidden := verifier.hidden_preds[key]
	if hidden.function == nil do return {}, true
	value = hidden.value
	value.ast = apply(hidden.function, ..args[:])
	append(&verifier.applied, value.ast)
	if value.kind == .Int do value = with_interval(value, hidden.interval)
	return value, true
}

BIG_PRED :: 30

has_forall_about_products :: proc(pred: ^Pred) -> bool {
	if pred.body == nil || pred.recursive || pred.body.type != .Forall do return false
	for part in nodes_in(pred.body) do if is_call(part) do for other in part.meanings do if other.recursive || other.body == nil do return false
	for part in nodes_in(pred.body) do if is_product_node(part) do return true
	return false
}

is_product_node :: proc(node: ^Ast_Node) -> bool { return node.id == .Times && first(node).type != .Int && last(node).type != .Int }

// Like is_prime(n): written out it would be a 'forall' inside of every 'forall' that is about it, and no name that Z3 could look for.
is_question_about_numbers :: proc(pred: ^Pred, params: []Binding) -> bool {
	if pred.body == nil || pred.recursive || len(params) == 0 do return false
	for param in params do if param.value.kind != .Int && param.value.kind != .Bool do return false
	has_quantifier := false
	for part in nodes_in(pred.body) {
		has_quantifier ||= part.type == .Forall || part.type == .Exists
		if is_call(part) do for other in part.meanings {
			if other.recursive || other.body == nil do return false
			for inner in nodes_in(other.body) do has_quantifier ||= inner.type == .Forall || inner.type == .Exists
		}
	}
	return has_quantifier
}

size_of_pred :: proc(pred: ^Pred) -> (size: int) {
	for part in nodes_in(pred.body) {
		size += 1
		if is_call(part) && len(part.meanings) == 1 && part.meanings[0].body != nil do size += size_of_pred(part.meanings[0])
	}
	return
}

is_simple :: proc(pred: ^Pred) -> bool {
	if pred.body == nil || pred.recursive do return false
	for part in nodes_in(pred.body) {
		if part.type == .Forall || part.type == .Exists do return false
		if is_call(part) do for other in part.meanings do if other.recursive || other.body == nil do return false
	}
	return true
}

// Then a proof about x * (y * z) and z * (x * y) needs nothing else about products.
add_facts_of_products :: proc(product: ^z3.Func_Decl) {
	x, y, z := fresh_constant("x", int_sort), fresh_constant("y", int_sort), fresh_constant("z", int_sort)
	pair := apply(product, x, y)
	zero, one := int_const(0), int_const(1)
	grows := implies(at_most(zero, x), and(implies(at_most(zero, y), at_most(zero, pair)), implies(at_most(one, y), at_most(x, pair))))
	append(&verifier.product_facts, for_all({x, y}, {pattern(pair)}, and(equal(pair, apply(product, y, x)), grows)))
	three := apply(product, pair, z)
	append(&verifier.product_facts, for_all({x, y, z}, {pattern(three)}, equal(three, apply(product, x, apply(product, y, z)))))
	for number in ([2]Term{zero, one}) {
		all := apply(product, x, number)
		append(&verifier.product_facts, for_all({x}, {pattern(all)}, equal(all, x if number == one else zero)))
	}
}

add_facts_of_division :: proc(hard: ^z3.Func_Decl, is_quotient: bool) {
	x, y, n := fresh_constant("x", int_sort), fresh_constant("y", int_sort), fresh_constant("n", int_sort)
	zero, one := int_const(0), int_const(1)
	a, b := apply(hard, x, n), apply(hard, y, n)
	is_usual := and(at_most(zero, x), less(zero, n))
	both := and(is_usual, at_most(zero, y))
	is_next := implies(equal(y, add(x, n)), equal(b, add(a, one) if is_quotient else a))
	if is_quotient {
		append(&verifier.hard_facts, for_all({x, n}, {pattern(a)}, implies(is_usual, and(is_between(a, {0, max(i128)}), and(at_most(a, x), implies(less(x, n), equal(a, zero)))))))
		append(&verifier.hard_facts, for_all({x, y, n}, {pattern(a, b)}, implies(both, and(is_next, implies(at_most(x, y), at_most(a, b))))))
	} else {
		append(&verifier.hard_facts, for_all({x, n}, {pattern(a)}, implies(is_usual, and(at_most(zero, a), and(less(a, n), implies(less(x, n), equal(a, x)))))))
		is_between_multiples := and(equal(a, zero), and(less(x, y), less(y, add(x, n))))
		append(&verifier.hard_facts, for_all({x, y, n}, {pattern(a, b)}, implies(both, and(is_next, implies(is_between_multiples, less(zero, b))))))
	}
}

// Only the preds, and x * y stays hidden: the same product is the same one, whatever it is.
with_open_preds :: proc(a: Term) -> Term {
	functions: [dynamic]^z3.Func_Decl
	results: [dynamic]Term
	product := function(PRODUCT, {int_sort, int_sort}, int_sort)
	with_hidden_products :: proc(a: Term, product: ^z3.Func_Decl) -> Term {
		if !slice.contains(verifier.hard_functions[:], product) do return a
		swaps: Swaps
		for part in subterms(a) do if is_operation(part, z3.OP_MUL) && sort_in(part) == int_sort && argument_count(part) == 2 && !is_number(argument(part, 0)) do swap(&swaps, part, apply(product, ..arguments(part)))
		return swapped(a, swaps)
	}
	for function, i in verifier.hard_functions do for _, pred in verifier.hidden_preds do if pred.function == function {
		append(&functions, function)
		append(&results, with_hidden_products(verifier.hard_results[i], product))
	}
	return replaced_functions(a, functions[:], results[:])
}

revealed :: proc(a: Term) -> Term { return replaced_functions(a, verifier.hard_functions[:], verifier.hard_results[:]) }

shifted :: proc(op: tokenizer.Token_Kind, left, right: Value) -> (value: Value, ok: bool) {
	if left.kind != .Sized && (left.kind != .Int || left.unbounded) || !with_bits_only() do return
	if left.kind == .Int do return convert_number(shifted(op, convert_number(left, type_of_sized(64, true)) or_return, right) or_return, type_int)
	right := right
	// To calculate with a number is a lot easier than with its bits, so x << uint(n) goes back to the n.
	if number, is_known := verifier.converted[right.ast]; is_known && number.kind == .Int {
		interval, least := interval_of(number), i128(-1 << 63) if right.length == 64 else 0
		if least <= interval.low && interval.high <= limits_of(right.type).high && !right.is_signed do right = number
	}
	distance, too_far := right.ast, false_formula
	#partial switch right.kind {
	case .Int:
		too_far = not(and(at_most(int_const(0), right.ast), less(right.ast, int_const(i64(left.length)))))
		distance = int_to_bits(right.ast, left.type)
	case .Sized:
		if right.length > left.length do too_far = not(z3.mk_bvult(z3_context, right.ast, known_bits(right.type, u64(left.length))))
		distance = resize_bits(right.ast, right.length, left.length)
	case: return
	}
	if !verifier.is_revealing && ast_kind(right.ast) != .NUMERAL_AST {
		// (x & (mask << k)) >> k == (x >> k) & mask for logical
		// shifts of equal width and distance, even when k >= width.
		if op == .Shr && !left.is_signed && is_operation(left.ast, z3.OP_BAND) && argument_count(left.ast) == 2 {
			for i in 0..<2 {
				m, found := verifier.left_shifts[argument(left.ast, i)]
				if !found || m[1] != right.ast do continue
				x := bits_value(left.type, argument(left.ast, 1-i))
				return binary_bits(.And, shifted(.Shr, x, right) or_return, bits_value(left.type, m[0]))
			}
		}
		term := hidden(op, left, right)
		if op == .Shl && !left.is_signed do verifier.left_shifts[term] = {left.ast, right.ast}
		return bits_value(left.type, term), true
	}
	result := binary_bits(op, left, bits_value(left.type, distance)) or_return
	beyond := known_bits(left.type, 0)
	if left.is_signed && op == .Shr do beyond = z3.mk_bvashr(z3_context, left.ast, known_bits(left.type, u64(left.length - 1)))
	result.ast = if_then_else(too_far, beyond, result.ast)
	if op == .Shr && !left.is_signed && right.kind == .Int {
		if upper, bounded := verifier.word_maxima[left.ast]; bounded do if k, known := known_number(right.ast); known && k >= 0 {
			verifier.word_maxima[result.ast] = upper >> uint(min(k, 64))
		}
	}
	return result, true
}

print_bits :: proc(value: Value, evaluated: Term) {
	if value.kind == .Sized && value.length > 64 {
		number := simplified(bits_to_int(evaluated, value.is_signed))
		log("%s", string(z3.get_numeral_string(z3_context, number)))
		return
	}
	n: u64
	if !z3.get_numeral_uint64(z3_context, evaluated, &n) {
		log("?")
		return
	}
	if value.kind == .Sized {
		if value.is_signed do log("%v", i64(n << uint(64 - value.length)) >> uint(64 - value.length))
		else do log("%v", n)
		return
	}
	log("{{")
	is_first := true
	length := min(value.length, 64)
	has :: proc(n: u64, i: int) -> bool { return n >> uint(i) & 1 == 1 }
	for i := 0; i < length; i += 1 {
		if !has(n, i) do continue
		if !is_first do log(", ")
		is_first = false
		if value.enumeration != nil {
			log(".%s", value.enumeration.members[i])
			continue
		}
		log("%v", value.lowest + i)
		last := i
		for last + 1 < length && has(n, last + 1) do last += 1
		if last < i + 2 do continue
		log("..=%v", value.lowest + last)
		i = last
	}
	log("}}")
}

built_in_call :: proc(name: string, arguments: []Value) -> (value: Value, known, ok: bool) {
	has_real := false
	for argument in arguments do has_real ||= argument.type != nil && argument.kind == .Real
	if has_real do if value, known, ok = built_in_of_reals(name, arguments); known do return
	if value, known, ok = built_in_of_complex(name, arguments); known do return
	if type := basic_type(name); type != nil && len(arguments) == 1 && type.kind != .Bool && type.kind != .String {
		if arguments[0].kind == .Bool && (type.kind == .Int || type.kind == .Sized) {
			n := if_then_else(arguments[0].ast, int_const(1), int_const(0))
			value, ok = convert_number(with_interval(int_value(n), {0, 1}), type)
			return value, true, ok
		}
		value, ok = convert_number(number_of_member(arguments[0]) if arguments[0].kind == .Enum else arguments[0], type)
		return value, true, ok
	}
	switch name {
	case "min", "max":
		if len(arguments) < 2 do return
		value = arguments[0]
		for other in arguments[1:] {
			is_less, comparable := binary(.Lt, other, value)
			x, y := with_same_type(value, other)
			if !comparable || x.type != y.type do return {}, true, false
			value = {type = x.type, ast = if_then_else(is_less.ast, x.ast, y.ast) if name == "max" else if_then_else(is_less.ast, y.ast, x.ast), unbounded = x.unbounded || y.unbounded, is_untyped = x.is_untyped && y.is_untyped}
		}
		return value, true, true
	case "clamp":
		if len(arguments) != 3 do return
		at_least, _, fits := built_in_call("max", arguments[:2])
		if !fits do return {}, true, false
		return built_in_call("min", {at_least, arguments[2]})
	case "abs":
		if len(arguments) != 1 do return
		is_negative := binary(.Lt, arguments[0], int_value(int_const(0))) or_return
		value = unary(.Sub, arguments[0]) or_return // of min(int) it is min(int), as in Odin
		value.ast = if_then_else(is_negative.ast, value.ast, arguments[0].ast)
		return value, true, true
	case "card":
		if len(arguments) != 1 || arguments[0].kind != .Bit_Set do return
		number := int_const(0)
		for i in 0..<arguments[0].length do number = add(number, if_then_else(bit_at(arguments[0].ast, i), int_const(1), int_const(0)))
		return int_value(number), true, true
	case "swizzle":
		if len(arguments) < 2 || arguments[0].kind != .Array do return
		places := make([]Term, len(arguments) - 1)
		for &place, i in places {
			place = arguments[i + 1].ast
			at := known_number(place) or_return
			if arguments[i + 1].kind != .Int || at < 0 || int(at) >= arguments[0].length do return
		}
		return chosen_elements(arguments[0], places), true, true
	case "count_trailing_zeros", "count_leading_zeros", "count_ones", "byte_swap":
		if len(arguments) != 1 do return
		value, ok = count_bits(name, arguments[0])
		return value, true, ok
	}
	return
}

MOST_VALUES :: 128
SMALL_SET :: 16
MOST_INSTANCES :: 1 << 20

// forall x in 0..<64 :: x in set is written out for each x. Returns false if there are too many or if it isn't about bits.
// With 32 places in a set it is faster to ask what x in set means, see is_in_bits().
is_expanded :: proc(var, body: ^Ast_Node, scope: ^Scope) -> (low, high: i64, expanded: bool) {
	if var.type_name.name != IN_RANGE do return
	low, high = known_range(var, scope) or_return
	return low, high, is_about_bits(body, var.text) || high - low <= SMALL_SET && is_about_sets(body, var.text)
}

known_range :: proc(var: ^Ast_Node, scope: ^Scope) -> (low, high: i64, is_small: bool) {
	first, first_ok := evaluate_node(var.children[0], scope)
	last, last_ok := evaluate_node(last(var), scope)
	if !first_ok || !last_ok || first.kind != .Int || last.kind != .Int do return
	low = known_number(first.ast) or_return
	high = known_number(last.ast) or_return
	return low, high, high - low < MOST_VALUES && verifier.instances < MOST_INSTANCES
}

is_about_sets :: proc(node: ^Ast_Node, name: string) -> bool {
	for part in nodes_in(node) do if (part.id == .In || part.id == .Not_In) && mentions(first(part), name) do return true
	return false
}

is_about_bits :: proc(node: ^Ast_Node, name: string, depth := 0) -> bool {
	if (node.id == .Shift_Left || node.id == .Shift_Right) && mentions(last(node), name) do return true
	if is_call(node) && depth < 5 do for pred in node.meanings do if pred.body != nil {
		for argument, i in node.children do if mentions(argument, name) && is_about_bits(pred.body, pred.params[i], depth + 1) do return true
	}
	for child in node.children do if is_about_bits(child, name, depth) do return true
	return false
}

has_bits :: proc(node: ^Ast_Node) -> bool {
	if node.id == .In || node.id == .Not_In do return true
	for child in node.children do if has_bits(child) do return true
	return false
}

expand_quantifier :: proc(node, body: ^Ast_Node, scope: ^Scope, low, high: i64, range: ^[2]Value = nil) -> (value: Value, ok: bool) {
	rest := new_clone(node^)
	rest.children = slice.clone_to_dynamic(node.children[1:])
	is_exists := node.type == .Exists
	value = bool_value(false_formula if is_exists else true_formula)
	depth := len(scope.bound)
	defer resize(&scope.bound, depth)
	verifier.expanding += 1
	defer verifier.expanding -= 1
	for i in low..=high {
		verifier.instances += 1
		resize(&scope.bound, depth)
		append(&scope.bound, Binding{name = first(node).text, value = int_value(int_const(i))})
		defer resize(&scope.bound, depth)
		instance := (evaluate_quantifier(rest, body, scope) or_return) if len(rest.children) > 1 else (evaluate_node(body, scope) or_return)
		if instance.kind != .Bool do return
		if range != nil {
			is_inside := and(at_most(range[0].ast, int_const(i)), at_most(int_const(i), range[1].ast) if .Inclusive in first(node).traversal_flags else less(int_const(i), range[1].ast))
			instance.ast = and(is_inside, instance.ast) if is_exists else implies(is_inside, instance.ast)
		}
		value.ast = or(value.ast, instance.ast) if is_exists else and(value.ast, instance.ast)
	}
	return value, true
}

is_built_in_call :: proc(name: string) -> bool {
	switch name {
	case "min", "max", "clamp", "abs", "card", "swizzle", "count_trailing_zeros", "count_leading_zeros", "count_ones", "byte_swap", "real", "imag", "conj", "complex": return true
	}
	return basic_name(name) != .None
}

// intrinsics.count_ones or builtin.abs
name_of_odin :: proc(e: ^ast.Expr) -> (name: string, is_own: bool) {
	selector := e.derived_expr.(^ast.Selector_Expr) or_return
	if outer := plain_name(selector.expr); outer != "intrinsics" && outer != "builtin" do return
	return selector.field.name, is_built_in_call(selector.field.name)
}

// The same under another name, like most :: max or the math.abs of core:math. It is "" if it isn't one of them.
built_in_behind :: proc(name: string) -> string {
	name := name
	for i in 0..<4 {
		value := find_declaration(name)
		if value == nil do return name if is_built_in_call(name) && (i == 0 || basic_name(name) == .None) else ""
		if its, is_own := name_of_odin(strip_parens(value)); is_own do return its
		name = plain_name(value)
	}
	return ""
}

bit_set_named :: proc(name: string) -> ^Type {
	type := type_named(name) if find_declaration(name) != nil else nil
	return type if type != nil && type.kind == .Bit_Set else nil
}
