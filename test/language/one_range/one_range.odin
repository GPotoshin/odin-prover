package one_range

// Who writes only a[l:u] and keeps the numbers of the whole slice has only changed their order in there.
// @Verif requires 0 <= l && l <= u && u <= len(a)
// @Verif modifies a[l:u]
// @Verif ensures is_permutation(old(a), a)
mix :: proc(a: []int, l, u: int) { if u - l > 1 do a[l], a[u - 1] = a[u - 1], a[l] }

// @Verif requires len(a) > 5 && forall k in 2..<5 :: a[k] > 0
// @Verif ensures forall k in 2..<5 :: a[k] > 0
// @Verif ensures is_permutation(old(a), a, 2, 5)
positive :: proc(a: []int) { mix(a, 2, 5) }

// @Verif requires len(a) > 5
// @Verif ensures is_permutation(a, old(a), 2, 5)
backwards :: proc(a: []int) { mix(a, 2, 5) }

// The slowest sort there is. That the last call permutes the whole slice says nothing about a[i:j], but together with the modifies it does.
/* @Verif
sorted_part :: pred(a: []int, from, to: int) { forall p in from..<to, q in p..<to :: a[p] <= a[q] }

requires 0 <= i && 0 <= j && j < len(a)
modifies a[i:j + 1]
ensures sorted_part(a, i, j + 1)
ensures is_permutation(old(a), a)
*/
slow_sort :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	slow_sort(a, i, m)
	slow_sort(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	slow_sort(a, i, j - 1)
}

// The same with a pred that takes one element after the other away. Without 'i <= len(a)' its 'from + 1' could be too large for an int.
/* @Verif
sorted_up_to :: pred(a: []int, from, to: int) { from + 1 >= to || sorted_up_to(a, from, to - 1) && forall p in from..<to :: a[p] <= a[to - 1] }

requires 0 <= i && i <= len(a) && 0 <= j && j < len(a)
ensures sorted_up_to(a, i, j + 1)
ensures is_permutation(old(a), a, i, j + 1)
*/
slow_sort_2 :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	slow_sort_2(a, i, m)
	slow_sort_2(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	slow_sort_2(a, i, j - 1)
}

main :: proc() {
	a := [?]int{9, 9, 3, 2, 1, 9}
	positive(a[:])
	assert(a == {9, 9, 1, 2, 3, 9})
	backwards(a[:])
	assert(a == {9, 9, 3, 2, 1, 9})
	slow_sort(a[:], 1, 4)
	assert(a == {9, 1, 2, 3, 9, 9})
	slow_sort_2(a[:], 0, 5)
	assert(a == {1, 2, 3, 9, 9, 9})
}
