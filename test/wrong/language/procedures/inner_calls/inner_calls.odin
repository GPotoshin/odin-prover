package inner_calls

Token :: struct { kind: int, text: string }
Parser :: struct { at: int, last: Token }

// @Verif requires p.at < 1000
// @Verif ensures p.at == old(p.at) + 1 && result.kind == old(p.at) && p.last == old(p.last)
next :: proc(p: ^Parser) -> (result: Token) { result = {p.at, "x"}; p.at += 1; return }

// @Verif requires p != nil
// @Verif ensures result == (number if flag else 0) + p.at
declare :: proc(p: ^Parser, number: int, flag: bool) -> int { return (number if flag else 0) + p.at }

// @Verif requires p.at == 5
// @Verif ensures result == 5 + 5
stale_wrong :: proc(p: ^Parser) -> int { return declare(p, next(p).kind, true) }

// @Verif requires p.at == 5
// @Verif ensures p.at == 7
twice_wrong :: proc(p: ^Parser) -> int { return declare(p, next(p).kind, next(p).kind == 6) }

// @Verif requires p.at == 5
// @Verif ensures p.at == 6
condition_wrong :: proc(p: ^Parser, b: bool) -> int { return declare(p, next(p).kind if b else 0, true) }

// @Verif requires p.at == 5
// @Verif ensures result == 5
field_wrong :: proc(p: ^Parser) -> int { return both(p.at, next(p).kind) }

both :: proc(a, b: int) -> int { return a if b == 5 else 0 }

main :: proc() {
	p := Parser{at = 5}
	assert(stale_wrong(&p) == 11)
	p = {at = 5}
	twice_wrong(&p)
	p = {at = 5}
	assert(condition_wrong(&p, false) == 5)
	p = {at = 5}
	assert(field_wrong(&p) == 5)
}
