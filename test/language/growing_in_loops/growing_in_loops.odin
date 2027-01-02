package growing_in_loops

// A loop that changes a field, behind a pointer and next to other ones

Stack :: struct { items: [dynamic]int, n: int }

// @Verif requires len(s.items) == 2
// @Verif ensures result == 2 && s.n == 2
writes_another_field :: proc(s: ^Stack) -> (result: int) {
	s.n = 0
	// @Verif invariant result == i && s.n == i && len(s.items) == 2
	for p, i in s.items {
		s.n += 1
		result += 1
	}
	return
}

// @Verif requires len(s.items) == 2
// @Verif ensures len(s.items) == 2 && s.items[0] == 0
writes_elements :: proc(s: ^Stack) { for p, i in s.items do s.items[i] = 0 }

Buf :: struct { buf: [dynamic]u8, off: int }

Gen :: struct { code: Buf, n: int }

// @Verif requires g != nil
// @Verif modifies g.code
// @Verif ensures len(g.code.buf) == old(len(g.code.buf)) + 1
put :: proc(g: ^Gen, x: u8) { append(&g.code.buf, x) }

// @Verif requires g != nil && n >= 0
// @Verif modifies g.code
// @Verif ensures len(g.code.buf) == old(len(g.code.buf)) + n
many :: proc(g: ^Gen, n: int) { for i in 0..<n do put(g, 1) }

// @Verif requires g != nil && n >= 0
// @Verif modifies g.code
// @Verif ensures len(g.code.buf) == old(len(g.code.buf)) + n
direct :: proc(g: ^Gen, n: int) { for i in 0..<n do append(&g.code.buf, 1) }

Count :: struct { pc: u32, reg: i32, other: u32 }

// @Verif requires c != nil && c.pc < 1000
// @Verif modifies c.pc
// @Verif ensures c.pc == old(c.pc) + 1
tick :: proc(c: ^Count) { c.pc += 1 }

// @Verif requires c != nil && c.pc < 100 && 0 <= c.reg && c.reg <= 7
// @Verif modifies c
// @Verif ensures c.pc == old(c.pc) + u32(c.reg) && c.reg == old(c.reg)
up_to_reg :: proc(c: ^Count) { for i in 0..<c.reg do tick(c) }

// @Verif requires c != nil && c.pc < 100 && 1 <= c.reg && c.reg <= 7
// @Verif modifies c
// @Verif ensures c.pc == old(c.pc) + u32(c.reg) - 1 && c.reg == old(c.reg)
down_to_zero :: proc(c: ^Count) { for i := c.reg - 2; i >= 0; i -= 1 do tick(c) }

main :: proc() {
	s: Stack
	append(&s.items, 1, 2)
	assert(writes_another_field(&s) == 2)
	g: Gen
	many(&g, 3)
	direct(&g, 2)
	assert(len(g.code.buf) == 5)
}
