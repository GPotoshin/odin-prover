package sidecars

Kind :: enum { A, B }

same :: proc(x, y: Kind) -> bool { return x == y }

twice :: proc(x: int) -> int { return 2 * x }

// The contract of a procedure in another one is called outer.inner.
sum_of_squares :: proc(x, y: int) -> int {
	square :: proc(x: int) -> int { return x * x }
	return square(x) + square(y)
}

main :: proc() { assert(same(.A, .A) && twice(3) == 6 && sum_of_squares(3, 4) == 25) }
