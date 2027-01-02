package never_returning

// What a procedure without an end doesn't prove: its own requires, what its arguments need, and the branch beside it.
import "core:os"

Checker :: struct {
	at: int,
	fatal: proc(c: ^Checker, pos: int, format: string, args: ..any) -> !,
}

// @Verif requires c != nil && c.fatal != nil
// @Verif ensures c.at == old(c.at) + 1 && c.at <= 9
step_wrong :: proc(c: ^Checker) {
	if c.at >= 10 do c->fatal(c.at, "too far: %d", c.at)
	c.at += 1
}

// @Verif requires c != nil
// @Verif ensures c.at <= 11
nil_wrong :: proc(c: ^Checker) {
	if c.at >= 10 do c.fatal(c, c.at, "too far: %d", c.at)
	c.at += 1
}

// @Verif requires c != nil && c.fatal != nil && len(a) == 2
// @Verif ensures c.at == old(c.at)
argument_wrong :: proc(c: ^Checker, a: []int) {
	if c.at == 10 do c->fatal(c.at, "%d", a[2])
}

// @Verif requires x == 3
forever :: proc(x: int) -> ! { for {} }

// @Verif requires x > 0
returns_wrong :: proc(x: int) -> ! { if x > 5 do for {}; assert(x > 5); forever(4) }

// @Verif ensures result > 0
breaks_requires_wrong :: proc(x: int) -> int {
	if x <= 0 do forever(4)
	return x
}

four :: proc(x: u32) -> (a, b, c, d: u8) { return u8(x), u8(x >> 8), u8(x >> 16), u8(x >> 24) }

// @Verif ensures result == len(xs)
count :: proc(xs: ..u8) -> int { return len(xs) }

// @Verif ensures result == 3
several_wrong :: proc(x: u32) -> int { return count(1, four(x), 2) }

second :: proc(xs: ..u8) -> u8 { return xs[2] }

// @Verif ensures result == 0x34
which_wrong :: proc() -> u8 { return second(1, four(0x1234), 2) }

main :: proc() {
	assert(which_wrong() == 0x12 && several_wrong(7) == 6)
	c := Checker{at = 9, fatal = proc(c: ^Checker, pos: int, format: string, args: ..any) -> ! { os.exit(1) }}
	step_wrong(&c)
	assert(c.at == 10)
}
