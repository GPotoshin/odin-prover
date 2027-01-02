package generic_inside

import "base:intrinsics"

// A procedure inside of a generic one can use the types and the constants of it. These have no clauses, so they are executed for the types of the call.

limits :: proc($T: typeid, base: int, neg: bool) -> (quotient, rest: T) {
	parts :: proc($B: int, neg: bool) -> (T, T) {
		when min(T) < 0 { if neg { return min(T) / T(B), -(min(T) % T(B)) } }
		return max(T) / T(B), max(T) % T(B)
	}
	switch base {
	case 2: return parts(2, neg)
	case 10: return parts(10, neg)
	}
	return max(T) / T(base), max(T) % T(base)
}

// @Verif requires 2 <= base && base <= 16
// @Verif ensures 0 <= rest && int(rest) < base && result > 0
// @Verif ensures int(result) * base + int(rest) == int(max(i64))
of_i64 :: proc(base: int) -> (result, rest: i64) {
	a, b := limits(i64, base, false)
	return a, b
}

// @Verif ensures result == 25 && rest == 5
of_u8 :: proc() -> (result, rest: u8) {
	a, b := limits(u8, 10, true)
	return a, b
}

// @Verif ensures result == -12 && rest == 8
of_i8 :: proc() -> (result, rest: i8) {
	a, b := limits(i8, 10, true)
	return a, b
}

// Two levels deep
largest :: proc(a, b: $T) -> T {
	choose :: proc(a, b: T) -> T {
		first :: proc(a, b: T) -> bool { return a > b }
		return a if first(a, b) else b
	}
	return choose(a, b)
}

// @Verif ensures result == (a if a > b else b)
largest_u32 :: proc(a, b: u32) -> u32 { return largest(a, b) }

// @Verif ensures a <= result && b <= result
largest_f64 :: proc(a, b: f64) -> f64 { return largest(a, b) }

// Here it has clauses, for every integer type.
// @Verif requires 0 <= a && 0 <= b
// @Verif ensures result == (a - b if a > b else b - a)
distance :: proc(a, b: $T) -> T where intrinsics.type_is_integer(T) {
	less :: proc(a, b: T) -> bool { return a < b }
	return b - a if less(a, b) else a - b
}

around :: proc($N: int, i: int) -> int {
	in_range :: proc(i: int) -> bool { return 0 <= i && i < N }
	return i if in_range(i) else 0
}

// @Verif ensures 0 <= result && result < 7
// @Verif ensures i == 3 ==> result == 3
around_7 :: proc(i: int) -> int { return around(7, i) }

main :: proc() {
	for base in 2..=16 {
		a, b := of_i64(base)
		assert(int(a) * base + int(b) == int(max(i64)) && 0 <= b && int(b) < base)
	}
	a, b := of_u8()
	c, d := of_i8()
	assert(a == 25 && b == 5 && c == -12 && d == 8)
	assert(largest_u32(3, 4) == 4 && largest_f64(9, 2) == 9 && distance(3, 5) == 2)
	assert(around_7(3) == 3 && around_7(8) == 0)
}
