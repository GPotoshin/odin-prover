package growing_in_loops

// The array grows or shrinks while a loop goes over it, and Odin looks at its length in each round.

Stack :: struct { items: [dynamic]int, n: int }

Outer :: struct { inner: Stack }

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
appended_wrong :: proc(s: ^Stack) -> (result: int) {
	for p in s.items {
		if len(s.items) < 4 do append(&s.items, 0)
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
popped_wrong :: proc(s: ^Stack) -> (result: int) {
	for p in s.items {
		pop(&s.items)
		result += 1
	}
	return
}

push :: proc(s: ^Stack) { if len(s.items) < 4 do append(&s.items, 0) }

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
by_helper_wrong :: proc(s: ^Stack) -> (result: int) {
	for p in s.items {
		push(s)
		result += 1
	}
	return
}

// @Verif requires len(o.inner.items) == 2
// @Verif ensures result == 2
inner_wrong :: proc(o: ^Outer) -> (result: int) {
	for p in o.inner.items {
		push(&o.inner)
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
local_wrong :: proc(s: Stack) -> (result: int) {
	t: Stack
	append(&t.items, 1, 2)
	for p in t.items {
		if len(t.items) < 4 do append(&t.items, 0)
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
by_pointer_wrong :: proc(s: ^Stack) -> (result: int) {
	items := &s.items
	for p in s.items {
		if len(items) < 4 do append(items, 0)
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
replaced_wrong :: proc(s: ^Stack) -> (result: int) {
	for p in s.items {
		s.items = {}
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
emptied_wrong :: proc(s: ^Stack) -> (result: int) {
	for p in s.items {
		s^ = {}
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
new_name_wrong :: proc(s: ^Stack) -> (result: int) {
	for p in s.items {
		items := &s.items
		if len(items) < 4 do append(items, 0)
		result += 1
	}
	return
}

// @Verif requires len(rows) == 1 && len(rows[0]) == 2
// @Verif ensures result == 2
row_wrong :: proc(rows: [][dynamic]int) -> (result: int) {
	for p in rows[0] {
		if len(rows[0]) < 4 do append(&rows[0], 0)
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
by_reference_wrong :: proc(s: ^Stack) -> (result: int) {
	for &p in s.items {
		if len(s.items) < 4 do append(&s.items, 0)
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2
deleted_wrong :: proc(s: ^Stack) -> (result: int) {
	for p in s.items {
		clear(&s.items)
		result += 1
	}
	return
}

Table :: struct { rows: [2][dynamic]int, other: [dynamic]int, n: int }

// @Verif requires len(t.rows[0]) == 2
// @Verif ensures result == 2
array_wrong :: proc(t: ^Table) -> (result: int) {
	for p in t.rows[0] {
		if len(t.rows[0]) < 4 do append(&t.rows[0], 0)
		result += 1
	}
	return
}

Buf :: struct { buf: [dynamic]u8, off: int }

Gen :: struct { code: Buf, n: int }

// @Verif requires g != nil && h != nil && n >= 1
// @Verif modifies g.code
// @Verif ensures g.code.off == old(g.code.off)
other_wrong :: proc(g, h: ^Gen, n: int) { for i in 0..<n { if len(g.code.buf) > 0 do g.code.buf[0] = 1; g.code.buf = h.code.buf } }

Count :: struct { pc: u32, reg: i32, other: u32 }

// @Verif requires c != nil && c.pc < 1000
// @Verif modifies c.pc
// @Verif ensures c.pc == old(c.pc) + 1
tick :: proc(c: ^Count) { c.pc += 1 }

// @Verif requires c != nil && c.pc < 100 && 1 <= c.reg && c.reg <= 7
// @Verif modifies c
// @Verif ensures c.pc == old(c.pc) + u32(c.reg) && c.reg == old(c.reg)
down_to_zero_wrong :: proc(c: ^Count) { for i := c.reg - 2; i >= 0; i -= 1 do tick(c) }

main :: proc() {
	make_two :: proc() -> (s: Stack) { append(&s.items, 1, 2); return }
	s := make_two(); assert(appended_wrong(&s) == 4)
	s = make_two(); assert(popped_wrong(&s) == 1)
	s = make_two(); assert(by_helper_wrong(&s) == 4)
	o := Outer{make_two()}; assert(inner_wrong(&o) == 4)
	s = make_two(); assert(by_pointer_wrong(&s) == 4)
	s = make_two(); assert(replaced_wrong(&s) == 1)
	s = make_two(); assert(emptied_wrong(&s) == 1)
}
