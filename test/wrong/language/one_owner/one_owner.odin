package one_owner

// A map is a pointer: after t := s both have the same one, so a write to t.m is one to s.m. 1prover allows one owner for each map.
import "core:slice"

S :: struct { m: map[int]int, n: int }

B :: struct { s: S, k: int }

same :: proc(s: S) -> S { return s }

// @Verif ensures result == old(len(s.m))
call_wrong :: proc(s: ^S) -> int {
	t := same(s^)
	t.m[77] = 5
	return len(s.m)
}

wrap :: proc(s: S) -> B { return B{s = s, k = 1} }

// @Verif requires 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
call_2_wrong :: proc(s: ^S) -> int {
	t := wrap(s^)
	t.s.m[77] = 5
	return s.m[77]
}

// @Verif requires 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
literal_wrong :: proc(s: ^S) -> int {
	t := B{s = s^}
	t.s.m[77] = 5
	return s.m[77]
}

// @Verif requires len(a) == 2 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
element_wrong :: proc(a: []S) -> int {
	a[1] = a[0]
	a[1].m[77] = 5
	return a[0].m[77]
}

// @Verif requires 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
field_wrong :: proc(s: ^S, t: ^S) -> int {
	t^ = s^
	t.m[77] = 5
	return s.m[77]
}

// @Verif requires 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
by_value_wrong :: proc(s: ^S) -> int { change(s^); return s.m[77] }

change :: proc(s: S) { s := s; s.m[77] = 5 }

// @Verif requires len(a) > 0 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
loop_wrong :: proc(a: []S) -> int {
	for x in a { x := x; x.m[77] = 5 }
	return a[0].m[77]
}

// @Verif requires len(a) > 0 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
loop_2_wrong :: proc(a: []S) -> int {
	t := a[0]
	t.m[77] = 5
	return a[0].m[77]
}

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
call_3_wrong :: proc(s: ^S) -> int {
	t := same(s^)
	t.m[77] = 5
	return s.m[77]
}

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
call_4_wrong :: proc(s: ^S) -> int {
	t := helper(s^)
	t.m[77] = 5
	return s.m[77]
}

helper :: proc(s: S) -> S { return s }

behind :: proc(s: ^S) -> S { return s^ }

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
call_5_wrong :: proc(s: ^S) -> int {
	t := behind(s)
	t.m[77] = 5
	return s.m[77]
}

// @Verif ensures result == x
id :: proc(x: $T) -> T { return x }

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
generic_wrong :: proc(s: ^S) -> int { t := id(s^); t.m[77] = 5; return s.m[77] }

// @Verif requires 77 in m && m[77] == 1
// @Verif ensures result == 1
generic_map_wrong :: proc(m: map[int]int) -> int { m := m; t := id(m); t[77] = 5; return m[77] }

// @Verif requires len(a) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
clone_wrong :: proc(a: []S) -> int { b := slice.clone(a); b[0].m[77] = 5; return a[0].m[77] }

// @Verif requires len(a) == 1 && len(b) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
copy_wrong :: proc(a, b: []S) -> int { copy(b, a); b[0].m[77] = 5; return a[0].m[77] }

element :: proc(a: []S) -> S { for x in a do return x; return {} }

// @Verif requires len(a) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
loop_element_wrong :: proc(a: []S) -> int { b := element(a); b.m[77] = 5; return a[0].m[77] }

two :: proc(s: S) -> (a: S, b: bool) { return s, true }

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
two_wrong :: proc(s: ^S) -> int { t, _ := two(s^); t.m[77] = 5; return s.m[77] }

U :: union { S, int }

in_union :: proc(s: S) -> U { return s }

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
union_wrong :: proc(s: ^S) -> int { u := in_union(s^); t := u.(S); t.m[77] = 5; return s.m[77] }

either :: proc(s: S, c: bool) -> S { return s if c else S{n = s.n} }

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
either_wrong :: proc(s: ^S) -> int { t := either(s^, true); t.m[77] = 5; return s.m[77] }

// @Verif requires b != nil && 77 in b.s.m && b.s.m[77] == 1
// @Verif ensures result == 1
inner_wrong :: proc(b: ^B) -> int { t := get(b^); t.m[77] = 5; return b.s.m[77] }

get :: proc(b: B) -> S { return b.s }

// @Verif requires 77 in m && m[77] == 1
// @Verif ensures result == 1
swap_wrong :: proc(m: map[int]int) -> int { m := m; f := proc(x: map[int]int) -> map[int]int { return x }; t := f(m); t[77] = 5; return m[77] }

// @Verif requires 77 in m && m[77] == 1
// @Verif ensures result == 1
append_wrong :: proc(s: S) -> int { a: [dynamic]S; append(&a, s); a[0].m[77] = 5; return s.m[77] }

// @Verif requires len(a) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
stale_wrong :: proc(a: []S) -> (result: int) {
	for x in a { a[0].m[77] = 5; result = x.m[77] }
	return
}

// @Verif requires s != nil && 0 in s && 77 in s[0].m && s[0].m[77] == 1
// @Verif ensures result == 1
lookup_wrong :: proc(s: ^map[int]S) -> int { x, ok := s[0]; x.m[77] = 5; return s[0].m[77] }

// @Verif requires s != nil && 0 in s && 77 in s[0].m && s[0].m[77] == 1
// @Verif ensures result == 1
lookup_2_wrong :: proc(s: ^map[int]S) -> int { if x, ok := s[0]; ok { x.m[77] = 5 }; return s[0].m[77] }

// @Verif requires s != nil && 77 in s.m && s.m[77] == 1
// @Verif ensures result == 1
into_union_wrong :: proc(s: ^S) -> int { u: U = S{}; u = s^; return s.m[77] }

// @Verif ensures result == 1
switch_wrong :: proc() -> int {
	s := S{m = make(map[int]int)}
	s.m[77] = 1
	u: U = s
	switch v in u { case S: w := v; w.m[77] = 5; case int: }
	return u.(S).m[77]
}

// @Verif requires len(a) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
block_wrong :: proc(a: []S) -> int { { x := a[0]; y := x; y.m[77] = 5 }; return a[0].m[77] }

// @Verif requires len(a) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
pointer_wrong :: proc(a: []S) -> int { x := a[0]; p := &a[0]; p.m[77] = 5; return x.m[77] }

// @Verif requires len(a) == 1 && 77 in a[0].m && a[0].m[77] == 1
// @Verif ensures result == 1
changed_wrong :: proc(a: []S) -> int { x := a[0]; change_behind(&a[0]); return x.m[77] }

// @Verif requires s != nil
// @Verif ensures 77 in s.m && s.m[77] == 5
change_behind :: proc(s: ^S) { s.m[77] = 5 }

main :: proc() {
	s := S{n = 1}
	s.m = make(map[int]int)
	s.m[77] = 1
	assert(call_2_wrong(&s) == 5)
	s.m[77] = 1
	a := []S{s, S{}}
	assert(element_wrong(a) == 5)
	s.m[77] = 1
	assert(by_value_wrong(&s) == 5)
	s.m[77] = 1
	assert(stale_wrong(a[:1]) == 5 && switch_wrong() == 5)
	s.m[77] = 1
	assert(pointer_wrong(a[:1]) == 5)
}
