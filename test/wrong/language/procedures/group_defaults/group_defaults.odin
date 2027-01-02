package group_defaults

add_to :: proc(p: ^int, by := 1) { p^ += by }
scaled :: proc(x: int, by: int = 3, more := 0) -> int { return x * by + more }
named :: proc(text: string, n := 7) -> int { return n }
change :: proc{add_to, scaled, named}

// @Verif requires -100 < x && x < 100
// @Verif ensures result == 3 * x + 6
with_number_wrong :: proc(x: int) -> int { return change(x) + change("a") }

// The one with the pointer adds 1, not 3.
// @Verif requires -100 < x && x < 100
// @Verif ensures result == x + 3
with_pointer_wrong :: proc(x: int) -> int { x := x; change(&x); return x }

main :: proc() { assert(with_number_wrong(1) == 10 && with_pointer_wrong(1) == 2) }
