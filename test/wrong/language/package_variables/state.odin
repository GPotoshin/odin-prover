package package_variables

// What a call does to a package variable, in every way there is to reach it

Emitter :: struct { pc: u32, reg: i32, lines: [4]int }

g: Emitter

count: int

written_table := [4]int{1, 2, 3, 4}

// @Verif requires g.pc < 100
// @Verif modifies g.pc
// @Verif ensures g.pc == old(g.pc) + 1
byte_out :: proc() { g.pc += 1 }

// @Verif requires count < 100
// @Verif ensures count == old(count) + 1 && result == count
next :: proc() -> int { count += 1; return count }

// @Verif requires count < 50
// @Verif ensures result == 2 * old(count)
two_wrong :: proc() -> int { a := next(); b := next(); return a + b }

// @Verif requires count < 50
// @Verif ensures count == old(count)
hides_wrong :: proc() { next() }

// @Verif ensures count == 0
at_start_wrong :: proc() {}

// @Verif ensures g == old(g)
shadow_wrong :: proc() {
	g.pc = 3
	g := Emitter{pc = 7}
	g.pc += 1
}

// @Verif ensures result == 3
of_written_table_wrong :: proc() -> int { return written_table[2] }

writes_table :: proc() { written_table[2] = 7 }

set_pc :: proc(e: ^Emitter) { e.pc = 5 }

// @Verif ensures g.pc == old(g.pc)
by_pointer_wrong :: proc() { set_pc(&g) }

// @Verif requires g.pc < 50
// @Verif ensures e.pc == 5 && g.pc == old(g.pc) + 1
both_change :: proc(e: ^Emitter) { e.pc = 5; byte_out() }

// @Verif requires g.pc < 50
// @Verif ensures g.pc == 6
twice_wrong :: proc() { both_change(&g) }

// @Verif requires count < 50
// @Verif ensures result == old(count)
order_wrong :: proc() -> int { return count + next() - next() }

apply :: proc(f: proc() -> int) -> int { return f() }

// @Verif requires count < 50
// @Verif ensures count == old(count)
value_wrong :: proc() { _ = apply(next) }

// @Verif requires count < 50
// @Verif ensures count == old(count)
variable_wrong :: proc() { f := next; _ = f() }

// @Verif requires g.pc == 3
// @Verif ensures g.pc == 7
copy_wrong :: proc() { h := g; h.pc = 7; g.reg = 1 }

maybe: Maybe(int)

// @Verif ensures maybe == nil
maybe_wrong :: proc() { maybe = 4 }

items: [dynamic]int

// @Verif ensures len(items) == old(len(items)) + 1 && items[len(items) - 1] == x
push :: proc(x: int) { append(&items, x) }

// @Verif requires len(items) > 0
// @Verif ensures result == old(items[len(items) - 1]) && len(items) == old(len(items)) - 1
take :: proc() -> int { return pop(&items) }

// @Verif ensures result == 6
push_and_take_wrong :: proc() -> int { push(5); return take() }

ages: map[string]int

// @Verif ensures ages["b"] == 4
set_age_wrong :: proc() { ages["a"] = 3 }

handler: proc(x: int) -> int

// @Verif ensures result == handler(1)
calls_handler_wrong :: proc() -> int { return handler(1) }

where_is: ^Emitter

// @Verif requires where_is != nil
// @Verif ensures e.pc == old(e.pc)
through_pointer_wrong :: proc(e: ^Emitter) { if e != nil do where_is.pc = 3 }

view: []int

// @Verif requires len(a) > 0 && len(view) > 0
// @Verif ensures a[0] == old(a[0])
through_slice_wrong :: proc(a: []int) { view[0] = 7 }

Form :: union { int, f32 }
form: Form
counts: map[string]int

// @Verif ensures result == 2
union_in_code_wrong :: proc() -> int {
	form = nil
	if form == nil { return 1 }
	return 2
}

// @Verif ensures result == 1
map_in_code_wrong :: proc() -> int {
	if counts == nil { return 2 }
	counts["a"] = 1
	return 1
}

main :: proc() {
	assert(two_wrong() == 3 && count == 2)
	hides_wrong()
	assert(count == 3)
	by_pointer_wrong()
	assert(g.pc == 5)
	twice_wrong()
	assert(g.pc == 6)
	writes_table()
	assert(of_written_table_wrong() == 7)
	value_wrong()
	assert(count == 4)
}
