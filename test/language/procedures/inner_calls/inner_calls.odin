package inner_calls

// A call in the arguments of another one can change something, if nothing else in there depends on that. It is executed first, as in Odin.

Token :: struct { kind: int, text: string }
Parser :: struct { at: int, last: Token }

// @Verif requires p.at < 1000
// @Verif ensures p.at == old(p.at) + 1 && result.kind == old(p.at) && p.last == old(p.last)
next :: proc(p: ^Parser) -> (result: Token) { result = {p.at, "x"}; p.at += 1; return }

// @Verif requires p != nil
// @Verif ensures result == (number if flag else 0) + p.at
declare :: proc(p: ^Parser, number: int, flag: bool) -> int { return (number if flag else 0) + p.at }

// @Verif requires p.at == 5
// @Verif ensures result == 5 + 6 && p.at == 6
as_argument :: proc(p: ^Parser) -> int { return declare(p, next(p).kind, true) }

// @Verif requires p.at == 5
// @Verif ensures result == 6 + 6
inside_of_another :: proc(p: ^Parser) -> int { x := declare(p, declare(p, next(p).kind, false), true); return x }

// @Verif requires 0 <= n && n < 100
// @Verif ensures result == n + 7 && p.at == 6
// @Verif requires p.at == 5
with_a_number :: proc(p: ^Parser, n: int) -> int { return sum(n, 2, next(p).kind) }

// @Verif requires abs(a) < 1000 && abs(b) < 1000 && abs(c) < 1000
// @Verif ensures result == a + b + c
sum :: proc(a, b, c: int) -> int { return a + b + c }

main :: proc() {
	p := Parser{at = 5}
	assert(as_argument(&p) == 11 && p.at == 6)
	p = {at = 5}
	assert(inside_of_another(&p) == 12)
	p = {at = 5}
	assert(with_a_number(&p, 3) == 10 && p.at == 6)
}
