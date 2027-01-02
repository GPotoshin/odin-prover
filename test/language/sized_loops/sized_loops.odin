package sized_loops

// Counters with a size. None of them wraps, and the round after the last one doesn't either.

// @Verif requires 0 <= n && n <= 100
// @Verif ensures result == int(n)
up_to :: proc(n: i32) -> (result: int) {
	// @Verif invariant result == int(i)
	for i in 0..<n do result += 1
	return
}

// @Verif requires 0 <= n && n <= 100
// @Verif ensures result == int(n) + 1
included :: proc(n: i32) -> (result: int) {
	// @Verif invariant result == int(i)
	for i in 0..=n do result += 1
	return
}

// @Verif ensures result == 255
bytes :: proc() -> (result: int) {
	// @Verif invariant result == int(i)
	for i in u8(0)..<255 do result += 1
	return
}

// @Verif requires 0 <= n && n <= 7 && len(a) == 7
indexed :: proc(a: []u8, n: i32) {
	// @Verif invariant true
	for i in 0..<n do assert(a[i] >= 0)
}

// @Verif requires n == 3
// @Verif ensures result == 6
typed :: proc(n: u8) -> (result: u8) {
	// @Verif invariant result == (0 if i == 1 else 1 if i == 2 else 3 if i == 3 else 6)
	for i in 1..=n do result += i
	return
}

// @Verif ensures result == 90
twice :: proc() -> (result: u8) {
	for i in u8(200)..<210 do if i == 209 do result = i + i - 72
	return
}

// @Verif ensures result == n
counts :: proc(n: u8) -> (result: u8) { for i := u8(0); i < n; i += 1 do result += 1; return }

// @Verif requires n >= 0 && n < max(i32)
// @Verif ensures result == n + 1
down_2 :: proc(n: i32) -> (result: i32) { for i := n; i >= 0; i -= 1 do result += 1; return }

// @Verif ensures result == n
down_u :: proc(n: u32) -> (result: u32) { for i := n; i > 0; i -= 1 do result += 1; return }

// @Verif ensures n == 300
ends_2 :: proc() -> (n: int) { for i := u16(0); i < 300; i += 1 do n += 1; return }

// @Verif ensures result >= 1
with_bits :: proc(x: u8) -> (result: u8) { result = 1; for i := u8(0); i < 200; i += 1 do result |= x & i; return }

// @Verif ensures result == -32768
i16_down :: proc() -> i16 { i := i16(0); for ; i > -32768; i -= 1 { }; return i }

// i <= n ends with i == n + 1, and nobody has to say so.
// @Verif requires n < 255
// @Verif ensures result == int(n) + 1
up_to_u8 :: proc(n: u8) -> int { c := 0; for i: u8 = 0; i <= n; i += 1 { c += 1 }; return c }

// @Verif requires 0 <= n && n < 255
// @Verif ensures result == int(n) + 1
up_to_i32 :: proc(n: i32) -> int { c := 0; for i: i32 = 0; i <= n; i += 1 { c += 1 }; return c }

// @Verif requires 0 <= n && n < 255
// @Verif ensures result == n + 1
up_to_int :: proc(n: int) -> int { c := 0; for i := 0; i <= n; i += 1 { c += 1 }; return c }

// @Verif requires n < 255
// @Verif ensures result == int(n) + 1
up_to_range :: proc(n: u8) -> int { c := 0; for i in 0..=n { c += 1 }; return c }

main :: proc() {
	assert(up_to_u8(254) == 255 && up_to_i32(7) == 8 && up_to_int(0) == 1 && up_to_range(254) == 255)
	assert(up_to(7) == 7 && included(7) == 8 && bytes() == 255 && typed(3) == 6 && twice() == 90)
	assert(counts(200) == 200 && down_2(3) == 4 && down_u(3) == 3 && ends_2() == 300 && i16_down() == -32768)
}
