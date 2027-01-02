package one_range

// @Verif requires 0 <= l && l <= u && u <= len(a)
// @Verif modifies a[l:u]
// @Verif ensures is_permutation(old(a), a)
mix :: proc(a: []int, l, u: int) { if u - l > 1 do a[l], a[u - 1] = a[u - 1], a[l] }

// @Verif requires len(a) > 5
// @Verif ensures is_permutation(old(a), a, 2, 4)
smaller_wrong :: proc(a: []int) { mix(a, 2, 5) }

// @Verif requires len(a) > 5 && forall k in 2..<4 :: a[k] > 0
// @Verif ensures forall k in 2..<4 :: a[k] > 0
in_part_wrong :: proc(a: []int) { mix(a, 2, 5) }

// @Verif requires len(a) > 5
// @Verif ensures is_permutation(old(a), a, 2, 5)
twice_wrong :: proc(a: []int) { mix(a, 2, 5); mix(a, 1, 4) }

// @Verif requires len(a) > 5
// @Verif ensures false
false_wrong :: proc(a: []int) { mix(a, 2, 5); mix(a, 1, 4); mix(a, 3, 3) }

// Without the modifies nobody knows where the numbers came from.
// @Verif requires 0 <= l && l <= u && u <= len(a)
// @Verif ensures is_permutation(old(a), a)
loose :: proc(a: []int, l, u: int) { if u - l > 1 do a[l], a[u - 1] = a[u - 1], a[l] }
// @Verif requires len(a) > 5
// @Verif ensures is_permutation(old(a), a, 2, 5)
unknown_wrong :: proc(a: []int) { loose(a, 2, 5) }

main :: proc() {
	a := [?]int{0, 1, 2, 3, 4, 5}
	smaller_wrong(a[:])
	assert(a == {0, 1, 4, 3, 2, 5}) // the 4 wasn't in a[2:4]
	in_part_wrong(a[:])
	twice_wrong(a[:])
	false_wrong(a[:])
	unknown_wrong(a[:])
}
