package types

Mistake :: enum i32 { None, Bad }

// @Verif ensures result == .None
no_error :: proc() -> Mistake { return nil }

// @Verif ensures result == (e == .None)
is_none :: proc(e: Mistake) -> bool { return e == nil }
