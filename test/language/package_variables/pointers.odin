package package_variables

// A pointer that is only read, like the one to the state of a whole program

Shared :: struct { n: int, small: bool, next: ^Shared }

shared: ^Shared

// @Verif requires shared != nil
// @Verif ensures result == (1 if shared.small else 2)
read :: proc() -> int { return 1 if shared.small else 2 }

// @Verif ensures result == (shared == nil)
is_nil :: proc() -> bool { return shared == nil }

// @Verif requires v != nil && shared != nil
// @Verif modifies v
// @Verif ensures v.k == shared.n
other :: proc(v: ^Other) { v.k = shared.n }

Other :: struct { k: int }
