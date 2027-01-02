package bound_slices

/* @Verif
sum_of :: func(a: []int) -> Zahl { 0 if len(a) == 0 else sum_of(a[:len(a) - 1]) + a[len(a) - 1] }
positive :: pred(a: []int) { forall k in 0..<len(a) :: a[k] > 0 }

of_one_wrong :: lemma(b: []int) {
	requires forall a: []int :: sum_of(a) == 2 * len(a)
	ensures sum_of(b) == 3 * len(b)
}
first_wrong :: lemma(n: int) { ensures forall a: []int :: positive(a) ==> a[0] > 0 }
other_length_wrong :: lemma(a: []int) { requires len(a) == 0  ensures forall a: []int :: sum_of(a) == 0 }
a_list_wrong :: lemma(n: int) { ensures sum_of([]int{1}) == 1 }
*/

// The one that is bound isn't the parameter.
// @Verif requires len(a) == 0
// @Verif ensures forall a: []int :: sum_of(a) == 0
same_name_wrong :: proc(a: []int) {}

// @Verif requires positive(a)
// @Verif ensures forall a: []int :: positive(a)
all_positive_wrong :: proc(a: []int) {}

main :: proc() {
	same_name_wrong({})
	all_positive_wrong({1})
}
