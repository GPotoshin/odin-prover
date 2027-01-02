package typed_definitions

// What Odin wouldn't compile isn't proved either: no number becomes one of another type without being told to.

import "base:intrinsics"

/* @Verif
all_are :: pred(a: []$T, x: T) { forall i in 0..<len(a) :: a[i] == x }
is_small :: pred(x: int) { x < 10 }
same :: pred(a, b: $T) { a == b }
below :: pred($N: int, x: int) { x < N }
twice :: func(x: $T) -> Zahl where intrinsics.type_is_integer(T) { 2 * Zahl(x) }
is_short :: pred(a: [$N]int) where N <= 4 { a[0] < N }
size_of_int :: func(x: int) -> Zahl { x }
size_of_bool :: func(x: bool) -> Zahl { 1 if x else 0 }
size :: func{size_of_int, size_of_bool}
int_size :: lemma(x: int) { ensures size(x) == x }
bool_size :: lemma(x: bool) { ensures size(x) <= 1 }
about_size :: lemma{int_size, bool_size}
*/

V :: struct { x: int }
Color :: enum { Red, Black }

// @Verif ensures a == b || a != b
two_sizes_wrong :: proc(a: i32, b: int) { }

// @Verif ensures a == b || a != b
two_signs_wrong :: proc(a: u8, b: i8) { }

// @Verif ensures a == b || a != b
two_floats_wrong :: proc(a: f32, b: f64) { }

// @Verif ensures a == b || a != b
int_and_float_wrong :: proc(a: int, b: f64) { }

// @Verif ensures a != 1.5
fraction_wrong :: proc(a: int) { }

// @Verif ensures a == true || a != true
int_and_bool_wrong :: proc(a: int) { }

// @Verif ensures c == 0 || c != 0
enum_and_int_wrong :: proc(c: Color) { }

// @Verif ensures a && true || !a
and_of_int_wrong :: proc(a: int) { }

// @Verif ensures is_small(a) || !is_small(a)
argument_wrong :: proc(a: i32) { }

// @Verif ensures is_small(a, a) || true
count_of_arguments_wrong :: proc(a: int) { }

// @Verif ensures same(a, b) || !same(a, b)
one_t_wrong :: proc(a: int, b: bool) { }

// @Verif requires all_are(a, true)
// @Verif ensures true
element_wrong :: proc(a: []int) { }

// @Verif requires below(a, a)
// @Verif ensures false
constant_wrong :: proc(a: int) { }

// @Verif ensures twice(a) == twice(a)
where_wrong :: proc(a: f64) { }

// @Verif ensures is_short(a) || !is_short(a)
too_long_wrong :: proc(a: [5]int) { }

// @Verif ensures size(a) == size(a)
no_member_wrong :: proc(a: string) { }

// @Verif ensures size(a) == 1
other_member_wrong :: proc(a: bool) { }

// @Verif ensures size(a) == 1
no_lemma_wrong :: proc(a: string) { // @Verif use about_size(a)
}

// @Verif ensures forall x: bool :: x + 1 == x
quantified_wrong :: proc() { }

/* @Verif
double :: func(x: $T) -> T { x + x }
*/
// @Verif requires x == 200
// @Verif ensures int(double(x)) == 400
too_large_wrong :: proc(x: u8) { }

// @Verif ensures int(result) == int(x) + int(x)
doubled_wrong :: proc(x: u8) -> u8 { return x + x }

main :: proc() {
	assert(size_of(V) == 8)
	other_member_wrong(false)
	assert(doubled_wrong(200) == 144)
}
