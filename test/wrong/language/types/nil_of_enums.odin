package types

Mistake :: enum i32 { None, Bad }

Without_Zero :: enum { Bad = 1, Worse }

// @Verif ensures result == (e == .Bad)
is_bad_wrong :: proc(e: Mistake) -> bool { return e == nil }

// @Verif ensures result == false
without_zero_wrong :: proc(e: Without_Zero) -> bool { return e == nil }
