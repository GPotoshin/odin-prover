package short_forms

/* @Verif
at_least :: pred(a: []int, n: int, from := 0) { forall k in from..<len(a) :: a[k] >= n }
add :: func(x: int, by: int = 1) -> Zahl { Zahl(x) + by }
*/

// @Verif requires n in 0..<10
// @Verif ensures result not_in 1..<10
not_in_wrong :: proc(n: int) -> int { return n + 1 }

// @Verif requires at_least(a, 3, 1)
// @Verif ensures at_least(a, 3)
without_the_first_wrong :: proc(a: []int) {}

// @Verif requires n < 100
// @Verif ensures result == add(n)
by_two_wrong :: proc(n: int) -> int { return n + 2 }

// It has no value for n.
// @Verif requires at_least(a)
one_missing_wrong :: proc(a: []int) {}

main :: proc() {
	assert(not_in_wrong(3) == 4 && by_two_wrong(1) == 3)
	without_the_first_wrong({1, 3})
}
