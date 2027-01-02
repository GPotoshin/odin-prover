package shapes

// The slow sort of ../one_range.odin. That it sorts can be said in many ways, and each of them is enough.

// Only neighbours are compared.
/* @Verif
sorted_neighbours :: pred(a: []int, l, u: int) { forall p in l..<u - 1 :: a[p] <= a[p + 1] }

requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_neighbours(a, i, j + 1)
ensures is_permutation(old(a), a, i, j + 1)
*/
sort_neighbours :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	sort_neighbours(a, i, m)
	sort_neighbours(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	sort_neighbours(a, i, j - 1)
}

// The pred counts up.
/* @Verif
sorted_from :: pred(a: []int, l, u: int) { l + 1 >= u || a[l] <= a[l + 1] && sorted_from(a, l + 1, u) }

requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_from(a, i, j + 1)
ensures is_permutation(old(a), a, i, j + 1)
*/
sort_counting :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	sort_counting(a, i, m)
	sort_counting(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	sort_counting(a, i, j - 1)
}

// The pred takes the last one away.
/* @Verif
sorted_to :: pred(a: []int, l, u: int) { l + 1 >= u || sorted_to(a, l, u - 1) && forall p in l..<u :: a[p] <= a[u - 1] }

requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_to(a, i, j + 1)
ensures is_permutation(old(a), a, i, j + 1)
*/
sort_last_one :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	sort_last_one(a, i, m)
	sort_last_one(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	sort_last_one(a, i, j - 1)
}

// Nobody says that the rest of a stays what it was. That is found, and proved with everything else.
/* @Verif
requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_pairs(a, i, j + 1)
ensures is_permutation(old(a), a)
*/
sort_whole :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	sort_whole(a, i, m)
	sort_whole(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	sort_whole(a, i, j - 1)
}

// And here nobody even says that the numbers are the same ones.
/* @Verif
sorted_pairs :: pred(a: []int, l, u: int) { forall p in l..<u, q in p..<u :: a[p] <= a[q] }

requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_pairs(a, i, j + 1)
*/
sort_silent :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	sort_silent(a, i, m)
	sort_silent(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	sort_silent(a, i, j - 1)
}

// a[i:j + 1] is only there if i <= j + 1.
/* @Verif
requires 0 <= i && 0 <= j && j < len(a) && i <= j + 1
ensures sorted_pairs(a, i, j + 1)
ensures is_permutation(old(a[i:j + 1]), a[i:j + 1])
*/
sort_slice :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	sort_slice(a, i, m)
	sort_slice(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	sort_slice(a, i, j - 1)
}

// The same for writes that don't swap anything
/* @Verif
requires 0 <= i && j < len(a)
ensures forall k in i..=j :: a[k] == 0
*/
clear_part :: proc(a: []int, i, j: int) {
	if i > j do return
	m := i + (j - i) / 2
	a[m] = 0
	clear_part(a, i, m - 1)
	clear_part(a, m + 1, j)
}

main :: proc() {
	for sort in ([]proc(a: []int, i, j: int){sort_neighbours, sort_counting, sort_last_one, sort_whole, sort_silent, sort_slice}) {
		a := [?]int{5, 2, 9, 2, 0, -3}
		sort(a[:], 0, len(a) - 1)
		assert(a == {-3, 0, 2, 2, 5, 9})
	}
	a := [?]int{1, 2, 3, 4}
	clear_part(a[:], 1, 2)
	assert(a == {1, 0, 0, 4})
}
