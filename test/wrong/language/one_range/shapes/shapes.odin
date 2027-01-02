package shapes

// What nobody has said is looked for, see unsaid.odin. But it is never believed without a proof, and it doesn't help these.

/* @Verif
sorted_pairs :: pred(a: []int, l, u: int) { forall p in l..<u, q in p..<u :: a[p] <= a[q] }
sorted_neighbours :: pred(a: []int, l, u: int) { forall p in l..<u - 1 :: a[p] <= a[p + 1] }

requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_pairs(a, i, j + 1)
*/
no_last_call_wrong :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	no_last_call_wrong(a, i, m)
	no_last_call_wrong(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
}

// It writes one number behind its part.
/* @Verif
requires 0 <= i && 0 <= j && j < len(a)
ensures forall k in i..=j :: a[k] == 0
ensures forall k in 0..<len(a) :: (k < i || k > j) ==> a[k] == old(a)[k]
*/
one_too_many_wrong :: proc(a: []int, i, j: int) {
	if i > j do return
	a[i] = 0
	if j + 1 < len(a) do a[j + 1] = 0
	one_too_many_wrong(a, i + 1, j)
}

// Sorted, but the numbers aren't the same ones.
/* @Verif
requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_neighbours(a, i, j + 1)
ensures is_permutation(old(a), a, i, j + 1)
*/
not_the_same_wrong :: proc(a: []int, i, j: int) {
	if i > j do return
	a[i] = 0
	not_the_same_wrong(a, i + 1, j)
}

// The smaller one goes to the end.
/* @Verif
requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_neighbours(a, i, j + 1)
*/
turned_wrong :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	turned_wrong(a, i, m)
	turned_wrong(a, m + 1, j)
	if a[m] < a[j] do a[m], a[j] = a[j], a[m]
	turned_wrong(a, i, j - 1)
}

// For a caller the clause that was found doesn't exist.
/* @Verif
requires 0 <= i && 0 <= j && j < len(a)
ensures sorted_pairs(a, i, j + 1)
*/
silent :: proc(a: []int, i, j: int) {
	if i >= j do return
	m := (i + j) / 2
	silent(a, i, m)
	silent(a, m + 1, j)
	if a[j] < a[m] do a[m], a[j] = a[j], a[m]
	silent(a, i, j - 1)
}

/* @Verif
requires len(a) > 3
ensures a[0] == old(a)[0]
*/
relies_on_it_wrong :: proc(a: []int) { silent(a, 1, 2) }
