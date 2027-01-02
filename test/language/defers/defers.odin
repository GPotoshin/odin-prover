package defers

// What is returned is known before something deferred runs, also when that depends on a condition.

// @Verif ensures result == 1
known_before :: proc(b: bool) -> int {
	x := 1
	defer if b { x = 2 }
	return x
}

// @Verif requires n != nil
// @Verif ensures result == old(n^) && n^ == (0 if old(n^) < 0 else old(n^))
take :: proc(n: ^int) -> int {
	defer if n^ < 0 { n^ = 0 } else { n^ += 0 }
	return n^
}

// The last one is the first that runs.
// @Verif requires n != nil
// @Verif ensures n^ == (4 if b else 2)
in_order :: proc(n: ^int, b: bool) {
	defer if b { n^ *= 2 }
	defer n^ = 2
	n^ = 1
}

// @Verif ensures has_rest == (len(text) > 1)
// @Verif ensures rest^ == (len(text) - 1 if len(text) > 0 else 0)
// @Verif requires rest != nil
without_first :: proc(text: string, rest: ^int) -> (has_rest: bool) {
	s := text
	defer if len(s) >= 0 { rest^ = len(s) }
	if s == "" { return }
	s = s[1:]
	return len(s) > 0
}

main :: proc() {
	assert(known_before(true) == 1 && known_before(false) == 1)
	n := -3
	assert(take(&n) == -3 && n == 0)
	in_order(&n, true)
	assert(n == 4)
	in_order(&n, false)
	assert(n == 2 && without_first("abc", &n) && n == 2 && !without_first("", &n) && n == 0)
}
