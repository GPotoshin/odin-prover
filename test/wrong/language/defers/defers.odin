package defers

// @Verif ensures result == 2
too_late_wrong :: proc(b: bool) -> int {
	x := 1
	defer if true { x = 2 }
	return x
}

// @Verif requires n != nil
// @Verif ensures n^ == 2
only_sometimes_wrong :: proc(n: ^int, b: bool) {
	defer if b { n^ = 2 }
	n^ = 1
}

// @Verif requires n != nil
// @Verif ensures n^ == 2
other_order_wrong :: proc(n: ^int, b: bool) {
	defer if b { n^ *= 2 }
	defer n^ = 2
}

main :: proc() {}
