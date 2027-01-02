package short_forms

// What makes a clause shorter: ranges after in and not_in, and parameters with a value.

/* @Verif
at_least :: pred(a: []int, n: int, from := 0, is_strict: bool = false) { forall k in from..<len(a) :: a[k] > n || !is_strict && a[k] == n }
add :: func(x: int, by: int = 1) -> Zahl { Zahl(x) + by }
halves :: func(x: Real, by: Real = 0.5) -> Real { x * by }
*/

// @Verif ensures result == (c in '0'..='9')
is_digit :: proc(c: rune) -> bool { return '0' <= c && c <= '9' }

// @Verif ensures result == (c not_in 'a'..='z' && c != ' ')
// @Verif ensures forall k in 0..<5 :: k not_in 5..<9
is_other :: proc(c: rune) -> bool { return !('a' <= c && c <= 'z') && c != ' ' }

// @Verif requires n in 0..<10
// @Verif ensures result in 1..=10 && result not_in 11..<20
next :: proc(n: int) -> int { return n + 1 }

// @Verif requires at_least(a, 3)
// @Verif ensures at_least(a, 2) && at_least(a, 3, 1) && at_least(a, 2, 0, true)
all_at_least :: proc(a: []int) {}

// @Verif requires n < 100
// @Verif ensures result == add(n) && add(n, 2) == add(result)
next_by_default :: proc(n: int) -> int { return n + 1 }

// @Verif ensures halves(2) == 1 && halves(2, 2) == 4
nothing :: proc() {}

main :: proc() {
	assert(is_digit('7') && !is_digit('a') && is_other('7') && !is_other('a') && !is_other(' '))
	assert(next(9) == 10 && next_by_default(4) == 5)
	all_at_least({3, 4})
	nothing()
}
