package parts_in_order

// The element behind the part is another one.
// @Verif requires 0 <= i && i < j && j < len(a)
// @Verif ensures is_permutation(old(a[i:j]), a[i:j])
too_short_wrong :: proc(a: []int, i, j: int) { a[i], a[j] = a[j], a[i] }

// @Verif requires 0 <= i && i <= j && j < len(a)
// @Verif ensures is_swapped(old(a[i:j + 1]), a[i:j + 1], 0, j)
index_of_whole_wrong :: proc(a: []int, i, j: int) { a[i], a[j] = a[j], a[i] }

// @Verif requires 0 <= i && i <= j && j < len(a)
// @Verif ensures is_permutation(old(a[i:j + 1]), a[i:j + 1])
sort_part :: proc(a: []int, i, j: int) { if a[j] < a[i] { a[i], a[j] = a[j], a[i] } }

// Nobody says that the rest of it is the same.
// @Verif requires 0 <= i && i <= j && j < len(a)
// @Verif ensures is_permutation(old(a), a)
without_modifies_wrong :: proc(a: []int, i, j: int) { sort_part(a, i, j) }

// @Verif requires is_permutation(a[2:5], b[2:5]) && len(a) == len(b) && len(a) > 6
// @Verif ensures is_permutation(a[1:6], b[1:6])
larger_wrong :: proc(a, b: []int) {}

// @Verif requires is_permutation(a[1:6], b[1:6]) && len(a) == len(b) && len(a) > 6
// @Verif ensures is_permutation(a[2:5], b[2:5])
smaller_wrong :: proc(a, b: []int) {}

// Other ends, so these are two different parts.
// @Verif requires len(a) > 3
// @Verif ensures is_permutation(a[1:3], a[0:2])
moved_wrong :: proc(a: []int) {}

main :: proc() {
	a := [?]int{1, 2, 3, 4, 5, 6, 7}
	too_short_wrong(a[:], 0, 3)
	index_of_whole_wrong(a[:], 0, 3)
	without_modifies_wrong(a[:], 0, 3)
	larger_wrong({0, 1, 2, 3, 4, 5, 6}, {0, 2, 2, 3, 4, 5, 6})
	smaller_wrong({0, 1, 2, 3, 4, 5, 6}, {0, 2, 1, 3, 4, 5, 6})
	moved_wrong(a[:])
}
