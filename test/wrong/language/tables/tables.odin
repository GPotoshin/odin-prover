package tables

Limits :: struct { low, high: int }

@(rodata)
sizes := [256]u8{0..=0x7f = 1, 0xc2..=0xdf = 2, 0xe0..=0xef = 3, 0xf0..=0xf4 = 4}
@(rodata)
limits := [10]Limits{2 = {1, 5}, 3 = {1, 5}, 7 = {-3, 0}, 8 = {2, 2}, 9 = {0, 0}}

// One beside the border of a run
// @Verif ensures b <= 0x80 ==> result == 1
first_wrong :: proc(b: u8) -> u8 { return sizes[b] }

// @Verif ensures b > 0xf3 ==> result == 0
last_wrong :: proc(b: u8) -> u8 { return sizes[b] }

// @Verif ensures b < 0xc2 ==> result == 1
gap_wrong :: proc(b: u8) -> u8 { return sizes[b] }

// @Verif requires i in 0..<10
// @Verif ensures result > 0
empty_wrong :: proc(i: int) -> int { return limits[i].high - limits[i].low + (1 if i >= 2 else 0) - (1 if i == 5 else 0) }

// @Verif requires i in 0..=10
// @Verif ensures result <= 2
outside_wrong :: proc(i: int) -> int { return limits[i].low }

// @Verif requires i in 0..<9 && j in 0..<9
// @Verif ensures result == (0 if i < 3 else 4)
written_wrong :: proc(i, j: int) -> int {
	table := [9]int{3..=8 = 4}
	table[j] = 7
	return table[i]
}

// @Verif ensures forall k in 0..<10 :: limits[k].low >= 0
in_forall_wrong :: proc() {}

main :: proc() {
	assert(first_wrong(0x80) == 0 && last_wrong(0xf4) == 4 && gap_wrong(0x90) == 0)
	assert(empty_wrong(0) == 0 && outside_wrong(8) == 2)
	assert(written_wrong(1, 1) == 7)
	in_forall_wrong()
}
