package library

// @Verif requires len(a) >= 3
// @Verif ensures a[0] == 'a' && a[1] == 'b' && result == 2 && a[2] == old(a[2])
text :: proc(a: []u8) -> int { return copy(a, "ab") }

// @Verif requires len(a) >= len(s)
// @Verif ensures forall i in 0..<len(s) :: a[i] == s[i]
any_text :: proc(a: []u8, s: string) { copy(a, s) }

// @Verif requires 0 <= n
// @Verif ensures len(result) == n
sized :: proc(n: int) -> [dynamic]int { a: [dynamic]int; resize(&a, n); return a }
