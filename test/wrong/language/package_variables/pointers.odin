package package_variables

// Somebody else can have the same pointer, or put another one there.

Shared :: struct { n: int, small: bool, next: ^Shared }

Holder :: struct { s: Shared, k: int }

shared: ^Shared

only_one: Shared

// @Verif requires shared != nil
// @Verif ensures result == (1 if shared.small else 2)
read :: proc() -> int { return 1 if shared.small else 2 }

// @Verif ensures result >= 1
nil_wrong :: proc() -> int { return 1 if shared.small else 2 }

// @Verif requires shared != nil
// @Verif ensures result == old(shared.n)
alias_wrong :: proc(v: ^Shared) -> int { v.n += 1; return shared.n }

// @Verif requires shared != nil
// @Verif ensures result == old(shared.n)
alias_2_wrong :: proc(v: ^Holder) -> int { v.s.n += 1; return shared.n }

// @Verif requires shared != nil
// @Verif ensures result == old(shared.n)
alias_3_wrong :: proc() -> int { only_one.n += 1; return shared.n }

// @Verif requires shared != nil && s != nil
// @Verif ensures result == old(shared.n)
replaced_wrong :: proc(s: ^Shared) -> int { shared = s; return shared.n }

// @Verif requires shared != nil && s != nil
// @Verif ensures result == old(shared.n)
by_call_wrong :: proc(s: ^Shared) -> int { set_shared(s); return shared.n }

set_shared :: proc(s: ^Shared) { shared = s }

// @Verif ensures result == 7
calls_nil_wrong :: proc() -> int { return read() + 5 }

// @Verif requires shared != nil
// @Verif ensures result == old(shared.n)
address_wrong :: proc(s: ^Shared) -> int { p := &shared; p^ = s; return shared.n }
