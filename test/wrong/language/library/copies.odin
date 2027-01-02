package library

// @Verif requires len(a) >= 1
// @Verif ensures a[0] == 'a' && result == 2
text_wrong :: proc(a: []u8) -> int { return copy(a, "ab") }

// @Verif requires len(a) >= 1 && len(s) >= 1
// @Verif ensures a[0] == old(a[0])
any_text_wrong :: proc(a: []u8, s: string) { copy(a, s) }

// @Verif ensures len(result) == n
sized_wrong :: proc(n: int) -> [dynamic]int { a: [dynamic]int; resize(&a, n); return a }
