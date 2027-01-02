package sized_loops

// Counters with a size: the range ends one later, or the counter wraps around.

// @Verif requires 0 <= n && n <= 100
// @Verif ensures result == int(n)
up_to_wrong :: proc(n: i32) -> (result: int) {
	// @Verif invariant result == int(i)
	for i in 0..=n do result += 1
	return
}

// @Verif ensures false
bytes_wrong :: proc() -> (result: int) { for i in u8(0)..=255 do result += 1; return }

// @Verif requires 0 <= n && n <= 8 && len(a) == 7
indexed_wrong :: proc(a: []u8, n: i32) {
	for i in 0..<n do assert(a[i] >= 0)
}

// @Verif ensures result == 0
turned_wrong :: proc(n: i32) -> (result: int) {
	for i in n..<5 do result += 1
	return
}

// @Verif requires n == 300
shifted_wrong :: proc(n: i32) -> (result: u8) {
	for i in 0..<n do result = u8(i)
	assert(result == 0)
	return
}

// @Verif ensures result
twice_wrong :: proc() -> bool {
	for i in u8(200)..<210 do if int(i + i) != 2 * int(i) do return false
	return true
}

// @Verif ensures result == n
counts_wrong :: proc(n: u8) -> (result: u8) { for i := u8(0); i <= n; i += 1 { result += 1; if result == 0 do break }; return }

// @Verif requires n > 2
// @Verif ensures result == n
down_u_wrong :: proc(n: u32) -> (result: u32) { for i := n; i > 1; i -= 1 do result += 1; return }

// @Verif ensures result
low_wrong :: proc(n: i8) -> bool { steps := 0; for i := n; i >= -128; i -= 1 { steps += 1; if steps > 300 do return false }; return true }

// @Verif requires n <= 4
// @Verif ensures result <= 4
shifted_up_wrong :: proc(n: u8) -> (result: u8) { for i := u8(252); i + 4 < n; i += 1 { result = i; if i == 255 do break }; return }

// @Verif ensures false
range_wrong :: proc() -> (n: int) { for i in u8(0)..=255 do n += 1; return }

// @Verif ensures false
bytes_by_hand_wrong :: proc() -> (n: int) { for i := u8(0); i < 255; i += 1 do n += 1; return }

// @Verif ensures false
bytes_3_wrong :: proc(m: u8) -> (n: int) { for i := u8(0); i <= m; i += 1 do n = 1; return }

main :: proc() {
	assert(up_to_wrong(7) == 8 && bytes_wrong() == 256 && turned_wrong(0) == 5 && !twice_wrong())
	assert(counts_wrong(3) == 4 && down_u_wrong(3) == 2 && !low_wrong(0) && shifted_up_wrong(4) == 255 && bytes_by_hand_wrong() == 255)
}
