package package_variables

// Package variables are read and written like parameters that nobody writes down. What a procedure changes, its callers know.

Emitter :: struct { pc: u32, reg: i32, lines: [4]int }

g: Emitter

count: int

limit := 10

table := [4]int{1, 2, 3, 4}

// @Verif requires g.pc < 100
// @Verif modifies g.pc
// @Verif ensures g.pc == old(g.pc) + 1
byte_out :: proc() { g.pc += 1 }

// @Verif requires g.pc < 98 && g.reg >= 2
// @Verif modifies g.pc, g.reg
// @Verif ensures g.pc == old(g.pc) + 2 && g.reg == old(g.reg) - 1
add :: proc() { g.reg -= 1; byte_out(); byte_out() }

// @Verif requires count < 100
// @Verif ensures count == old(count) + 1 && result == count
next :: proc() -> int { count += 1; return count }

// @Verif requires count < 50
// @Verif ensures result == 2 * old(count) + 3
two_of_them :: proc() -> int { a := next(); b := next(); return a + b }

// @Verif ensures g.reg == old(g.reg)
byte_twice :: proc() { if g.pc < 90 { byte_out(); byte_out() } }

// @Verif ensures result == 1
shadowed :: proc() -> u32 {
	g := Emitter{pc = 1}
	if g.pc < 90 do byte_out_if()
	return g.pc
}

byte_out_if :: proc() { if g.pc < 90 do byte_out() }

// @Verif ensures result == old(g.pc)
// @Verif ensures g == old(g)
before_and_after :: proc() -> u32 {
	x := g.pc
	g := Emitter{pc = 7}
	g.pc += 1
	return x
}

// @Verif ensures g.pc == 0 && g.reg == 0
reset :: proc() { g = {} }

// @Verif ensures result == 3
of_table :: proc() -> int { return table[2] }

// @Verif ensures result == 10
limit_of :: proc() -> int { return limit }

set_pc :: proc(e: ^Emitter) { e.pc = 5 }

// @Verif ensures g.pc == 5
by_pointer :: proc() { set_pc(&g) }

// @Verif requires g.pc < 50
// @Verif ensures e.pc == 5 && g.pc == old(g.pc) + 1
both_change :: proc(e: ^Emitter) { e.pc = 5; byte_out() }

// @Verif requires 0 <= n && n <= 3 && g.pc < 10
// @Verif ensures g.pc == old(g.pc) + u32(n)
many :: proc(n: int) {
	// @Verif invariant 0 <= i && i <= n && g.pc == old(g.pc) + u32(i)
	for i in 0..<n do byte_out()
}

// @Verif ensures result == 1
shadowed_by_local :: proc() -> u32 {
	g := Emitter{pc = 1}
	byte_out_if()
	return g.pc
}

// @Verif requires g.pc == 3
// @Verif ensures result == 6 && g.pc == 3
in_a_loop :: proc() -> (result: u32) {
	a := [3]u32{1, 2, 3}
	// @Verif invariant result == (0 if i == 0 else 1 if i == 1 else 3 if i == 2 else 6)
	for g, i in a do result += g
	return
}

// @Verif requires g.pc == 3
// @Verif ensures result == 7 && g.pc == 4
in_blocks :: proc() -> u32 {
	x := g.pc
	{
		g := Emitter{pc = 50}
		g.pc += 1
	}
	g.pc += 1
	if g := x; g == 3 do x = g
	return x + g.pc
}

// @Verif requires g.pc == 3
// @Verif ensures result == 3
its_parameter :: proc(g: Emitter) -> u32 { return g.pc }

// @Verif ensures result == g.pc
as_parameter :: proc(g: Emitter) -> u32 { byte_out_if(); return g.pc }

// @Verif requires g.pc == 3
// @Verif ensures g.pc == 3
copied :: proc() { h := g; h.pc = 7 }

// @Verif requires g.pc == 3
// @Verif ensures g.pc == 7
pointed :: proc() { h := &g; h.pc = 7 }

Shape :: union { int, f32 }

shape: Shape

// @Verif ensures shape == nil
clear_shape :: proc() { shape = nil }

// It isn't a pointer, so its value can be nil.
// @Verif ensures result == 1 && shape == nil
cleared_and_asked :: proc() -> int {
	shape = nil
	if shape == nil { return 1 }
	return 2
}

// @Verif ensures result == (shape == nil)
has_none :: proc() -> bool { return shape == nil }

items: [dynamic]int

// @Verif ensures len(items) == old(len(items)) + 1 && items[len(items) - 1] == x
push :: proc(x: int) { append(&items, x) }

// @Verif requires len(items) > 0
// @Verif ensures result == old(items[len(items) - 1]) && len(items) == old(len(items)) - 1
take :: proc() -> int { return pop(&items) }

// @Verif ensures result == 5
push_and_take :: proc() -> int { push(5); return take() }

ages: map[string]int

// @Verif ensures ages["a"] == 3
set_age :: proc() { ages["a"] = 3 }

name := "odin"

// @Verif ensures result == "odin"
name_of :: proc() -> string { return name }

title: string

// @Verif ensures title == s
set_title :: proc(s: string) { title = s }

big := 1

// @Verif ensures result == 0
shifted :: proc() -> int { return big << 64 }

main :: proc() {
	byte_out()
	g.reg = 4
	add()
	assert(g.pc == 3 && two_of_them() == 3)
	assert(shadowed() == 1 && before_and_after() == 4)
	reset()
	assert(g.pc == 0 && of_table() == 3 && limit_of() == 10)
	by_pointer()
	assert(g.pc == 5)
	g.pc = 3
	assert(in_a_loop() == 6 && in_blocks() == 7)
	run_preds()
	clear_shape()
	assert(cleared_and_asked() == 1)
	push(3)
	assert(has_none() && take() == 3 && push_and_take() == 5 && name_of() == "odin" && shifted() == 0)
}
