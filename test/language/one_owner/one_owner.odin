package one_owner

// A map is a pointer. What is only read, or made here, can be handed on.

S :: struct { m: map[int]int, n: int }

// @Verif ensures result == x
id :: proc(x: $T) -> T { return x }

// @Verif requires s != nil
// @Verif ensures 77 in s.m && s.m[77] == 5
change_behind :: proc(s: ^S) { s.m[77] = 5 }

// @Verif requires len(a) == 1
// @Verif ensures result == a[0].n
looked :: proc(a: []S) -> int { x := a[0]; return x.n }

// @Verif requires len(a) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
looked_2 :: proc(a: []S) -> int { x := a[0]; return x.m[77] }

// @Verif ensures result == -1 || a[result].n == n
looked_3 :: proc(a: []S, n: int) -> int { for x, i in a do if x.n == n do return i; return -1 }

// @Verif ensures result == -1 || a[result].n == n
looked_4 :: proc(a: []S, n: int) -> int { #reverse for x, i in a do if x.n == n do return i; return -1 }

// @Verif ensures result.n == n
fresh_one :: proc(n: int) -> (result: S) { result.m = make(map[int]int); result.n = n; return result }

// @Verif ensures result.n == n
fresh_2 :: proc(n: int, c: bool) -> S { s := S{n = n}; return s if c else S{n = n} }

// @Verif ensures result == 1
fresh_3 :: proc() -> int { a := fresh_one(3); b := fresh_one(4); a.m[1] = 1; b.m[1] = 2; return a.m[1] }

main :: proc() {
	a := []S{S{n = 4}, S{n = 5}}
	assert(looked(a[:1]) == 4 && looked_3(a, 5) == 1 && looked_4(a, 4) == 0 && fresh_3() == 1 && fresh_2(3, true).n == 3)
}
