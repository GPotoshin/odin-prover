package witnesses

// Nobody says here that there is a witness, or the clause is about another one.

// @Verif witness n: Nat

// a[n] is the 7 that there is
// @Verif requires n < len(a) && a[n] == 7
// @Verif ensures result >= 0 && result <= n && a[result] == 7
find :: proc(a: []int) -> int {
	for x, i in a do if x == 7 do return i
	return -1
}

// Nobody says that there is a 7
// @Verif requires len(a) > 3
// @Verif ensures result >= 0
caller_wrong :: proc(a: []int) -> int { return find(a) }

// Some 7 is there, but that doesn't make it the one that we have
// @Verif requires len(a) > 3 && a[2] == 7
// @Verif ensures result <= n
other_wrong :: proc(a: []int) -> int { return find(a) }

// @Verif ensures true
changes_it_wrong :: proc(a: []int) {
	// @Verif ghost n = 3
}

// @Verif requires len(a) > 1
// @Verif ensures a[0] == old(a[0]) + len(a) - 1
labels_wrong :: proc(a: []u8) {
	a[0] += 1
	// @Verif invariant a[0] == at(a[0], outer) + u8(i - 1)
	outer: for i in 1..<len(a) {
		if a[i] == 0 do continue outer
		a[0] += 1
	}
}

is_small :: proc(x: int) -> bool { return x < 10 }

/* @Verif
small :: pred(x: u8) { x < 10 }
large :: pred(x: Zahl) { x >= 10 }
both_wrong :: lemma() { ensures forall x :: small(x) || large(x) }
both :: lemma() { ensures forall x: u8 :: small(x) || large(Zahl(x)) }
inside :: lemma(a: []int, n: int) { requires forall x in a :: x >= 0 && n > 0 requires len(a) > 0 ensures n > 0 }
*/

// @Verif witness low, high: int

// @Verif requires low <= x && x < high
// @Verif ensures low <= result && result < high
next_wrong :: proc(x: int) -> int { return x + 1 }
