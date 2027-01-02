package arrays

// @Verif ensures len(result) == len(a) && forall i in 0..<len(a) :: result[i] == a[i]
same :: proc(a: []int) -> []int { return a }

// But it isn't a copy.
// @Verif requires len(a) > 0
// @Verif ensures a[0] == old(a[0])
same_wrong :: proc(a: []int) { b := same(a); b[0] = 7 }

// @Verif requires is_disjoint(to, from) && len(to) == len(from)
// @Verif ensures forall i in 0..<len(to) :: to[i] == from[i] + 1
take :: proc(to, from: []int) { for i in 0..<len(to) do to[i] = from[i] + 1 }

// @Verif requires len(a) > 3
// @Verif ensures a[3] == old(a[3])
// @Verif ensures p^ == 7
set :: proc(p: ^int, a: []int) { p^ = 7 }

// @Verif ensures result == 0
by_result_wrong :: proc() -> int {
	a: [100]int
	b := same(a[:])
	b[0] = 5
	return a[0]
}

// @Verif ensures len(result) == 100 && result[0] == 0
gone_wrong :: proc() -> []int {
	a: [100]int
	return same(a[:])
}

// @Verif ensures len(result) == 50 && result[0] == 0
gone_part_wrong :: proc() -> []int {
	a: [100]int
	b := a[:]
	return same(b[50:])
}

// @Verif ensures false
overlap_wrong :: proc() {
	a: [100]int
	take(a[:], a[:])
}

// @Verif ensures false
overlap_part_wrong :: proc(i: int) {
	a: [100]int
	if i < 0 || i >= 49 do return
	take(a[i:50], a[50 - i:])
}

// @Verif ensures false
pointer_wrong :: proc() {
	a: [100]int
	set(&a[3], a[:])
}

// @Verif ensures result == 1
part_wrong :: proc() -> int {
	a: [100]int
	b: [100]int
	take(a[10:20], b[10:20])
	return a[20]
}

// @Verif ensures a[0] == 200
large_wrong :: proc(a: [100]u8) {}

Box :: struct { a: [100]int, s: int }
// @Verif ensures result == 0
field_wrong :: proc() -> int {
	b: Box
	take(b.a[1:], b.a[:99])
	return b.a[1]
}
