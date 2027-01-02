package nil_pointers

Box :: struct { size: int, items: [dynamic]int }

// @Verif ensures result == 2
asks_wrong :: proc(n: ^int) -> int {
	if n == nil { return 1 }
	n^ = 2
	return 2
}

// @Verif ensures result == 2
box_wrong :: proc(box: ^Box) -> int {
	if nil == box { return 1 }
	box.size = 2
	return 2
}

// @Verif ensures true
too_early_wrong :: proc(n: ^int) {
	n^ = 2
	if n == nil { return }
}

// @Verif ensures true
by_default_wrong :: proc(n: ^int = nil) { n^ = 2 }

// @Verif ensures result == 2
renamed_wrong :: proc(n: ^int) -> int {
	m := n
	if m == nil { return 1 }
	m^ = 2
	return 2
}

// @Verif ensures true
grows_nothing_wrong :: proc(box: ^Box) {
	append(&box.items, 1)
	if box == nil { return }
}

// @Verif ensures n^ == 2
always_there_wrong :: proc(n: ^int) { if n != nil { n^ = 2 } }

// @Verif requires n != nil
// @Verif ensures n^ == 2
write :: proc(n: ^int) { n^ = 2 }

// @Verif ensures true
nobody_asks_wrong :: proc() { write(nil) }

// @Verif ensures true
hands_it_on_wrong :: proc(n: ^int = nil) { write(n) }

read :: proc(n: ^int) -> int { return n^ }

// @Verif ensures true
reads_it_wrong :: proc(n: ^int = nil) {
	x := read(n)
	if n != nil { n^ = x }
}

// @Verif ensures result == 2
no_array_wrong :: proc(a: ^[dynamic]int) -> int {
	if a == nil { return 1 }
	append(a, 1)
	return 2
}

// @Verif ensures true
through_another_name_wrong :: proc(n: ^int = nil) {
	m := n
	m^ = 6
}

// @Verif ensures true
read_through_it_wrong :: proc(n: ^int = nil) -> int {
	m := n
	x := m^
	if n != nil { n^ = 3 }
	return x
}

main :: proc() {}
