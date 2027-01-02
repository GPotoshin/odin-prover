package package_variables

level: int
row: [4]int

/* @Verif
is_low :: pred() { level < 10 }
all_low :: pred(n: int) { forall k in 0..<4 :: row[k] < n }
both_low :: pred(n: int) { is_low() && all_low(n) }
far :: pred(n: Nat) { n == 0 || level > 0 && far(n - 1) }
*/

// @Verif requires both_low(5)
// @Verif ensures both_low(5)
up_wrong :: proc() { level += 1 }

// @Verif requires both_low(5)
// @Verif ensures is_low() == old(is_low())
same_wrong :: proc() { level += 1 }

// @Verif requires all_low(5)
// @Verif ensures all_low(5)
write_wrong :: proc() { row[2] = 5 }

// @Verif requires is_low()
// @Verif ensures is_low()
loop_wrong :: proc(n: int) {
	// @Verif invariant old(is_low())
	for i in 0..<n { level = i }
}

// @Verif requires is_low()
// @Verif ensures is_low()
two_at_once_wrong :: proc() { write_level(20) }

// @Verif ensures level == n
write_level :: proc(n: int) { level = n }

// It only counts, so it is a forall about the variable.
// @Verif requires far(3)
// @Verif ensures level > 1
itself_wrong :: proc() {}
