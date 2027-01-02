package typed_definitions

// Every parameter of a pred, a func and a lemma has a type, and what works for a procedure of Odin works for them too: $T, a constant $N,
// 'where', and a group for several definitions with one name.

import "base:intrinsics"

/* @Verif
// for a slice of anything
all_are :: pred(a: []$T, x: T) { forall i in 0..<len(a) :: a[i] == x }

// for an array of any length, and the length is a number in there
all_in :: pred(a: [$N]$T, x: T) { forall i in 0..<N :: a[i] == x }

holds :: pred(b: Box($T), x: T) { b.value == x }

every_value :: pred(m: map[$K]$V, x: V) { forall k in m :: m[k] == x }

below :: pred($N: int, x: int) { x < N }

is_zero :: pred($T: typeid, x: T) { x == T(0) }

in_order :: pred(a: []$T, less: proc(x, y: T) -> bool) { forall i in 0..<len(a), j in 0..<i :: !less(a[i], a[j]) }

times :: func(a: []$T, x: T) -> Nat { 0 if len(a) == 0 else times(a[:len(a) - 1], x) + (1 if a[len(a) - 1] == x else 0) }

// only for some types
twice :: func(x: $T) -> Zahl where intrinsics.type_is_integer(T) { 2 * Zahl(x) }
is_short :: pred(a: [$N]$T) where N <= 4 { a[0] == a[N - 1] }

// The types decide which one is meant, as in size :: proc{size_of_int, size_of_slice}
size_of_int :: func(x: int) -> Zahl { abs(Zahl(x)) }
size_of_bool :: func(x: bool) -> Zahl { 1 if x else 0 }
size_of_slice :: func(a: []$T) -> Zahl { len(a) }
of_numbers :: func{size_of_int, size_of_bool}
size :: func{of_numbers, size_of_slice}

kind_of_integer :: func(x: $T) -> Zahl where intrinsics.type_is_integer(T) { 1 }
kind_of_float :: func(x: $T) -> Zahl where intrinsics.type_is_float(T) { 2 }
kind :: func{kind_of_integer, kind_of_float}

// A lemma is proved for every T.
front :: lemma(a: []$T, x: T, n: int) {
	requires all_are(a, x) && 0 <= n && n <= len(a)
	ensures all_are(a[:n], x)
}
grows :: lemma(x: $T) where intrinsics.type_is_integer(T) {
	requires x > 0
	ensures twice(x) > Zahl(x)
}
int_size :: lemma(x: int) { ensures size(x) >= 0 }
bool_size :: lemma(x: bool) { ensures size(x) <= 1 }
about_size :: lemma{int_size, bool_size}
*/

Box :: struct($T: typeid) { value: T }

// @Verif requires all_are(a, 3) && all_are(b, true) && len(a) > 1 && len(b) > 0
// @Verif ensures a[1] == 3 && b[0]
slices :: proc(a: []int, b: []bool) { }

// @Verif requires all_in(a, 3) && all_in(b, 'x')
// @Verif ensures a[2] == 3 && b[1] == 'x'
arrays :: proc(a: [3]int, b: [2]rune) { }

// @Verif requires holds(b, 3) && every_value(m, 7) && "a" in m
// @Verif ensures b.value == 3 && m["a"] == 7
inside_of_types :: proc(b: Box(int), m: map[string]int) { }

// @Verif requires below(5, a) && is_zero(u8, b)
// @Verif ensures a <= 4 && b == 0
constants :: proc(a: int, b: u8) { }

// @Verif requires in_order(a, less) && len(a) > 1
// @Verif ensures !less(a[1], a[0])
procedures :: proc(a: []int, less: proc(x, y: int) -> bool) { }

// @Verif requires len(a) == 1 && a[0]
// @Verif ensures times(a, true) == 1
recursive :: proc(a: []bool) { }

// @Verif requires a > 0 && is_short(c)
// @Verif ensures twice(a) == twice(b) ==> a == int(b)
// @Verif ensures c[0] == c[2]
only_for_some :: proc(a: int, b: u8, c: [3]int) { }

// @Verif requires a >= 0
// @Verif ensures size(a) == a && size(b) <= 1 && size(c) == len(c)
// @Verif ensures kind(a) == 1 && kind(d) == 2
groups :: proc(a: int, b: bool, c: []u8, d: f32) { }

// @Verif requires a > 0
// @Verif ensures twice(a) > Zahl(a)
uses_lemmas :: proc(a: i32, b: bool) { /* @Verif
	use grows(a)
	use about_size(b) */ }

positive_int :: proc(a: int) -> bool { return a > 0 }
positive_bool :: proc(a: bool) -> bool { return a }
positive :: proc{positive_int, positive_bool}

// The groups of the code can be used too.
// @Verif requires positive(a) && positive(b)
// @Verif ensures a > 0 && b
groups_of_the_code :: proc(a: int, b: bool) { }

// In the type of its parameter, so it overflows where the code does.
/* @Verif
double :: func(x: $T) -> T { x + x }
*/
// @Verif ensures result == double(x)
doubled :: proc(x: u8) -> u8 { return x + x }

// @Verif requires x == 200
// @Verif ensures double(x) == 144 && double(int(x)) == 400 && double(Zahl(x)) == 400
types_of_double :: proc(x: u8) { }

main :: proc() {
	slices({3, 3}, {true})
	groups_of_the_code(1, true)
	assert(positive(1) && positive(true))
	assert(doubled(200) == 144)
	types_of_double(200)
}
