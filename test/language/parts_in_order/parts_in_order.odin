package parts_in_order

// is_permutation and is_swapped about a part of a slice, also if a call has changed a smaller part of it.

// @Verif requires 0 <= i && i <= j && j < len(a)
// @Verif ensures is_permutation(old(a[i:j + 1]), a[i:j + 1]) && is_swapped(old(a[i:j + 1]), a[i:j + 1], 0, j - i)
swap_ends :: proc(a: []int, i, j: int) { a[i], a[j] = a[j], a[i] }

// @Verif requires 0 <= i && i <= j && j < len(a)
// @Verif modifies a[i:j + 1]
// @Verif ensures is_permutation(old(a[i:j + 1]), a[i:j + 1])
slow_sort :: proc(a: []int, i, j: int) {
	if i == j { return }
	m := (i + j) / 2
	slow_sort(a, i, m)
	slow_sort(a, m + 1, j)
	if a[m] > a[j] { a[m], a[j] = a[j], a[m] }
	slow_sort(a, i, j - 1)
}

// The whole slice, when the call only says something about a part
// @Verif requires 0 <= i && i <= j && j < len(a)
// @Verif ensures is_permutation(old(a), a)
whole :: proc(a: []int, i, j: int) { slow_sort(a, i, j) }

// @Verif requires len(a) > 3
// @Verif ensures is_permutation(old(a[1:]), a[1:])
two_parts :: proc(a: []int) {
	slow_sort(a, 1, 2)
	slow_sort(a[2:], 0, 1)
}

// @Verif requires is_permutation(a[2:5], b[2:5]) && len(a) == len(b) && len(a) > 6
// @Verif requires a[1] == b[1] && a[5] == b[5]
// @Verif ensures is_permutation(a[1:6], b[1:6], 1, 4)
larger_part :: proc(a, b: []int) {}

main :: proc() {
	a := [?]int{4, 3, 2, 1, 0}
	slow_sort(a[:], 1, 3)
	assert(a == {4, 1, 2, 3, 0})
	swap_ends(a[:], 0, 4)
	assert(a == {0, 1, 2, 3, 4})
	whole(a[:], 0, 4)
	two_parts(a[:])
	larger_part({0, 1, 2, 3, 4, 5, 6}, {0, 1, 3, 2, 4, 5, 7})
}
