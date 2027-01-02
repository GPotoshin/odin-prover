package package_variables

// A pred can be about a variable of the package, and it is about what that has where the pred is used.

level: int
row: [4]int
first_ones := [3]int{1, 2, 3}

/* @Verif
is_low :: pred() { level < 10 }
all_low :: pred(n: int) { forall k in 0..<4 :: row[k] < n }
both_low :: pred(n: int) { is_low() && all_low(n) }
distance :: func(x: int) -> Zahl { Zahl(x) - level }
begins_with :: pred(n: int) { first_ones[0] == n }
// It calls itself and only counts, so it is a forall, and then it can be about a variable too.
is_up_for :: pred(n: Nat) { n == 0 || level > n && is_up_for(n - 1) }
*/

// @Verif requires both_low(5)
// @Verif ensures old(both_low(5)) && level == old(level) + 1 && all_low(5)
up :: proc() { level += 1 }

// @Verif requires both_low(5) && level < 5
// @Verif ensures both_low(6)
up_and_write :: proc() { up(); row[2] = 5 }

// @Verif requires level >= 0 && is_low()
// @Verif ensures !is_low() && distance(10) == 0
to_the_limit :: proc() {
	// @Verif invariant level >= 0 && level <= 10
	for level < 10 { level += 1 }
}

// @Verif requires is_low() && distance(0) < 0
// @Verif ensures distance(old(level)) == -1
by_one :: proc() {
	before := level
	level += 1
	// @Verif assert distance(before) == -1
}

// @Verif ensures begins_with(1) && !begins_with(2)
of_first_ones :: proc() {}

// @Verif requires is_up_for(3) && level < 100
// @Verif ensures is_up_for(3) && level > 4
up_again :: proc() { level += 1 }

run_preds :: proc() {
	level, row = 0, {}
	up_and_write()
	assert(level == 1 && row[2] == 5)
	to_the_limit()
	assert(level == 10)
	level = 3
	by_one()
	assert(level == 4)
	of_first_ones()
}
