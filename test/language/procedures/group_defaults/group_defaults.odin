package group_defaults

// Which procedure of a group is called depends on the number of arguments, their names and their types, and what is left out has its default.

add_to :: proc(p: ^int, by := 1) { p^ += by }
scaled :: proc(x: int, by: int = 3, more := 0) -> int { return x * by + more }
named :: proc(text: string, n := 7) -> int { return n }
change :: proc{add_to, scaled, named}

// @Verif requires -100 < x && x < 100
// @Verif ensures result == x + 1
with_pointer :: proc(x: int) -> int { x := x; change(&x); return x }

// @Verif requires -100 < x && x < 100
// @Verif ensures result == 3 * x + 7
with_number :: proc(x: int) -> int { return change(x) + change("a") }

// @Verif requires -100 < x && x < 100
// @Verif ensures result == 2 * x + 5
with_name :: proc(x: int) -> int { return change(x, 2, more = 5) }

main :: proc() { assert(with_pointer(3) == 4 && with_number(2) == 13 && with_name(1) == 7) }
