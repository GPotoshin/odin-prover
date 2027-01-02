package package_variables

// The same through groups, generic procedures, slices, callbacks, and the variables of another package
import "model"

number: int

cells: [4]int

// @Verif requires model.g.pc < 50
// @Verif ensures model.g.pc == old(model.g.pc)
outside_wrong :: proc() { model.step() }

// @Verif ensures result == 7
keeps_wrong :: proc() -> int { model.keep(7); model.keep(8); return model.kept() }

set_int :: proc(x: int) { number = x }

set_bool :: proc(x: bool) { number = 1 if x else 0 }

set :: proc{set_int, set_bool}

// @Verif ensures number == 3
by_group_wrong :: proc() { set(3); set(true) }

set_any :: proc(x: $T, times := 2) { number = int(x) * times }

// @Verif ensures number == 8
by_default_wrong :: proc() { set_any(4, 3) }

sum_to_g :: proc(xs: ..int) { number = 0; for x in xs do number += x }

// @Verif ensures number == 0
variadic_wrong :: proc() { sum_to_g(1, 2) }

// @Verif ensures number == 3
deferred_wrong :: proc() { defer number = 5; number = 3 }

fill :: proc(a: []int, x: int) { a[0] = x }

// @Verif ensures cells[0] == old(cells[0])
fills_wrong :: proc() { fill(cells[:], 3) }

// @Verif ensures cells[0] == old(cells[0])
part_wrong :: proc() { s := cells[:]; s[0] = 3 }

// @Verif requires len(a) > 0
// @Verif ensures a[0] == old(a[0])
writes_cells :: proc(a: []int) { cells[0] = 1 }

// @Verif ensures cells[0] == old(cells[0])
gives_cells_wrong :: proc() { writes_cells(cells[:]) }

outer :: proc() -> int {
	inner :: proc() -> int { number = 4; return number }
	number := 7
	return inner() + number
}

// @Verif ensures number == old(number)
by_nested_wrong :: proc() -> int { x := outer(); return x }

call_it :: proc(f: proc()) { f() }

// @Verif ensures number == old(number)
by_callback_wrong :: proc() { call_it(one_more) }

one_more :: proc() { number ~= 1 }

callbacks := [2]proc(){one_more, one_more}

// @Verif ensures number == old(number)
by_table_wrong :: proc() { callbacks[0]() }

@(rodata) fixed_callbacks := [2]proc(){one_more, one_more}

// @Verif ensures number == old(number)
by_fixed_table_wrong :: proc() { fixed_callbacks[0]() }

@(private = "file") mine: int

// @Verif ensures mine == 1
one_in_this_file :: proc() { mine = 1 }
