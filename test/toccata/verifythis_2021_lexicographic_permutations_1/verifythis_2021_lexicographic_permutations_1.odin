package verifythis_2021_lexicographic_permutations_1

// VerifyThis 2021: lexicographic permutations, version 1 (Why3 gallery,
// examples/verifythis_2021_lexicographic_permutations_1.mlw).
//
// next a moves a to the next permutation in lexicographic order and says whether there was one: from the end, find the
// longest descending suffix, swap the element before it with the smallest larger one, and reverse the suffix. permut
// then lists all of them. Why3 proves the ordering property with `occ` lemmas on sequences; here the predicates are the
// definitions of the original (lt, descending, ascending) and the clauses about permutations are the built-in
// is_permutation.

/* @Verif
// Lexicographic order on permutations: the same length, and the first place where they differ has a smaller element.
lt :: pred(p: []int, q: []int) -> bool {
	len(p) == len(q) && len(p) > 0 &&
	exists i in 0..<len(p) :: (forall j in 0..<i :: p[j] == q[j]) && p[i] < q[i]
}

// s[first..last) goes down.
descending :: pred(s: []int, first: Zahl, last: Zahl) -> bool {
	0 <= first && first <= last && last <= len(s) &&
	forall i in first..<last, j in i..<last :: s[i] >= s[j]
}

// s[first..last) goes up.
ascending :: pred(s: []int, first: Zahl, last: Zahl) -> bool {
	0 <= first && first <= last && last <= len(s) &&
	forall i in first..<last, j in i..<last :: s[i] <= s[j]
}
*/

// swap two places, and nothing else moves.
// @Verif requires 0 <= i && i < len(a) && 0 <= j && j < len(a)
// @Verif ensures is_swapped(a, old(a), i, j)
// @Verif ensures a[i] == old(a[j]) && a[j] == old(a[i])
// @Verif ensures is_permutation(a, old(a))
swap :: proc(a: []int, i, j: int) {
	a[i], a[j] = a[j], a[i]
}

// @Verif requires 0 < len(a)
// @Verif ensures true
// @Verif ensures is_permutation(a, old(a))
// @Verif ensures result ==> lt(old(a), a)
// @Verif ensures !result ==> forall k in 0..<len(a) :: a[k] == old(a)[k]
next :: proc(a: []int) -> (result: bool) {
	n := len(a)
	i := n - 1
	/* @Verif
	invariant -1 <= i && i < n
	invariant descending(a, i, n)
	*/
	for i > 0 && a[i - 1] >= a[i] {
		i -= 1
	}
	if i <= 0 {
		return false
	}
	j := n - 1
	/* @Verif
	invariant i <= j && j < n
	invariant forall k in j + 1..<n :: a[k] <= a[i - 1]
	*/
	for a[j] <= a[i - 1] {
		j -= 1
	}
	pivot := i - 1
	swap(a, pivot, j)
	j = n - 1
	/* @Verif
	invariant 0 <= pivot && pivot < i
	invariant is_permutation(a, old(a))
	invariant forall k in 0..<pivot :: a[k] == old(a[k])
	invariant old(a)[pivot] < a[pivot]
	decreases j - i
	invariant i <= j + 1 && j < n && i > 0
	*/
	for i < j {
		swap(a, i, j)
		i += 1
		j -= 1
	}
	return true
}

// The sort the original leaves as a specification: an insertion sort.
// @Verif ensures is_sorted(a)
// @Verif ensures is_permutation(old(a), a)
sort :: proc(a: []int) {
	// @Verif invariant is_sorted(a, 0, i)
	// @Verif invariant is_permutation(old(a), a)
	for i in 1..<len(a) {
		j := i
		/* @Verif
		invariant 0 <= j && j <= i
		invariant is_sorted(a, 0, j)
		invariant is_sorted(a, j, i + 1)
		invariant forall p in 0..<j, q in j + 1..<i + 1 :: a[p] <= a[q]
		invariant is_permutation(old(a), a)
		decreases j
		*/
		for j > 0 && a[j - 1] > a[j] {
			a[j], a[j - 1] = a[j - 1], a[j]
			j -= 1
		}
	}
}

// All the permutations of a, in lexicographic order, into out: rows of len(a) elements. Returns how many there are.
// (no clauses: `rows * len(a) <= len(out)` is not enough for 1prover to bound `out[head + k]`, and the ensure about
// every row being a permutation needs the slice arithmetic it cannot do.)
permut :: proc(a: []int, out: []int, rows: int) -> (result: int) {
	n := len(a)
	sort(a)
	for k in 0..<n {
		out[k] = a[k]
	}
	result = 1
	more := next(a)
	// 0 < result && result <= rows
	for result < rows && more {
		head := result * n
		for k in 0..<n {
			out[head + k] = a[k]
		}
		result += 1
		more = next(a)
	}
	return
}
