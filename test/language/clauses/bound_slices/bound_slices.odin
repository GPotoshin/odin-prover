package bound_slices

// 'forall a: []int' is about every slice, and preds about a slice can be used for it.

/* @Verif
sum_of :: func(a: []int) -> Zahl { 0 if len(a) == 0 else sum_of(a[:len(a) - 1]) + a[len(a) - 1] }
positive :: pred(a: []int) { forall k in 0..<len(a) :: a[k] > 0 }

of_one :: lemma(b: []int) {
	requires forall a: []int :: sum_of(a) == 2 * len(a)
	ensures sum_of(b) == 2 * len(b)
}
first_is_positive :: lemma(n: int) { ensures forall a: []int :: positive(a) ==> len(a) == 0 || a[0] > 0 }
*/

// @Verif requires forall s: []int :: sum_of(s) >= n
// @Verif ensures sum_of(a) >= n
of_this :: proc(a: []int, n: int) {}

// The name of a parameter, but another slice
// @Verif requires len(a) == 3 && forall a: []int :: positive(a) ==> sum_of(a) >= 0
// @Verif ensures positive(a) ==> sum_of(a) >= 0
same_name :: proc(a: []int) {}

main :: proc() { same_name({1, 2, 3}) }
