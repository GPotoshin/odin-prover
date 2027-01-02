package nil_pointers

// A pointer that something is written through belongs to the caller, and it can still be nil if the code asks for that.

// @Verif ensures result == value
// @Verif ensures digits != nil ==> digits^ == value
parse :: proc(value: int, digits: ^int = nil) -> int {
	defer if digits != nil { digits^ = value }
	return value
}

// @Verif ensures result == 3
without_it :: proc() -> int { return parse(3) }

// @Verif ensures result == 3
with_nil :: proc() -> int { return parse(3, nil) }

// @Verif ensures result == 7
with_a_variable :: proc() -> int {
	n := 0
	parse(7, &n)
	return n
}

// @Verif ensures digits != nil ==> digits^ == 5
handed_on :: proc(digits: ^int) -> bool {
	parse(5, digits)
	return digits == nil
}

Box :: struct { size: int, items: [dynamic]int }

// @Verif ensures result == (box != nil)
// @Verif ensures box != nil ==> box.size == 2
reset :: proc(box: ^Box) -> bool {
	if box == nil { return false }
	box.size = 2
	return true
}

// Nobody asks here, so the clause says it, and a call has to show it.
// @Verif requires box != nil
// @Verif ensures box.size == old(box.size) + 1
grow :: proc(box: ^Box) { box.size += 1 }

// @Verif ensures box != nil ==> box.size == 3
both :: proc(box: ^Box) { if reset(box) { grow(box) } }

// It has no clauses, so it is executed where it is called.
set_if_there :: proc(place: ^int, value: int) { if place != nil { place^ = value } }

// @Verif ensures result == 4
by_execution :: proc() -> int {
	x := 1
	set_if_there(nil, 9)
	set_if_there(&x, 4)
	return x
}

// @Verif ensures n != nil ==> n^ == 6 && result == 6
// @Verif ensures n == nil ==> result == 0
another_name :: proc(n: ^int) -> int {
	m := n
	if m == nil { return 0 }
	m^ = 6
	return m^
}

main :: proc() {
	n := 1
	assert(without_it() == 3 && with_nil() == 3 && with_a_variable() == 7)
	assert(handed_on(nil) && !handed_on(&n) && n == 5)
	box := Box{size = 9}
	both(&box)
	both(nil)
	assert(another_name(nil) == 0 && another_name(&n) == 6)
	assert(box.size == 3 && !reset(nil) && by_execution() == 4)
}
