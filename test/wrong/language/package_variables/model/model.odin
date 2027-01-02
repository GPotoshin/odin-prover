package model
State :: struct { pc: int, lines: [4]int }
g: State
@(private) hidden := 5
@(private) secret: int

// @Verif requires g.pc < 100
// @Verif ensures g.pc == old(g.pc) + 1 && g.lines == old(g.lines)
step :: proc() { g.pc += 1 }

// @Verif ensures result == 5
get :: proc() -> int { return hidden }

// @Verif ensures secret == x
keep :: proc(x: int) { secret = x }
// @Verif ensures result == secret
kept :: proc() -> int { return secret }
