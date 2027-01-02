package never_returning

// A procedure that gives back '!' never comes back, so what is behind the call only has to hold for the other way.
import "core:fmt"
import "core:os"

Checker :: struct {
	at: int,
	fatal: proc(c: ^Checker, pos: int, format: string, args: ..any) -> !,
}

// @Verif requires c != nil && c.fatal != nil
// @Verif ensures c.at == old(c.at) + 1 && c.at <= 10
step :: proc(c: ^Checker) {
	if c.at >= 10 do c->fatal(c.at, "too far: %d", c.at)
	c.at += 1
}

// @Verif requires x == 3
forever :: proc(x: int) -> ! { for {} }

// @Verif ensures result > 0
positive :: proc(x: int) -> int {
	if x <= 0 do forever(3)
	return x
}

four :: proc(x: u32) -> (a, b, c, d: u8) { return u8(x), u8(x >> 8), u8(x >> 16), u8(x >> 24) }

// @Verif ensures result == len(xs)
count :: proc(xs: ..u8) -> int { return len(xs) }

// @Verif ensures result == 6
several :: proc(x: u32) -> int { return count(1, four(x), 2) }

first :: proc(xs: ..u8) -> u8 { return xs[1] }

// @Verif ensures result == 0x34
which :: proc() -> u8 { return first(1, four(0x1234), 2) }

main :: proc() {
	assert(several(7) == 6 && which() == 0x34 && positive(4) == 4)
	c := Checker{at = 3, fatal = proc(c: ^Checker, pos: int, format: string, args: ..any) -> ! { fmt.eprintln(pos); os.exit(1) }}
	step(&c)
	assert(c.at == 4)
}
