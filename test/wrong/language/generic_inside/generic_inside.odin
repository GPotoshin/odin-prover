package generic_inside

half :: proc($T: typeid) -> T {
	part :: proc($B: int) -> T { return max(T) / T(B) }
	return part(2)
}

// @Verif ensures result == max(i64) / 2
of_another_type_wrong :: proc() -> i64 { return i64(half(i32)) }

// @Verif ensures result == 126
of_i8_wrong :: proc() -> i8 { return half(i8) }

around :: proc($N: int, i: int) -> int {
	in_range :: proc(i: int) -> bool { return 0 <= i && i < N }
	return i if in_range(i) else 0
}

// @Verif ensures result == (i if 0 <= i && i < 7 else 0)
with_another_number_wrong :: proc(i: int) -> int { return around(6, i) }

main :: proc() {}
