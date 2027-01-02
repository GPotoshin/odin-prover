package package_variables
import "model"

@(private = "file") mine: int

number: int

both: struct { a, b: int }

cells: [4]int

// @Verif ensures mine == 1
one_in_this_file :: proc() { mine = 1 }

// @Verif requires model.g.pc < 50
// @Verif ensures model.g.pc == old(model.g.pc) + 2
outside :: proc() { model.step(); model.step() }

// @Verif ensures model.g.pc == 9
writes_outside :: proc() { model.g.pc = 9 }

// @Verif ensures result == 7
keeps :: proc() -> int { model.keep(7); return model.kept() }

// @Verif ensures result == 5
gets :: proc() -> int { return model.get() }

set_int :: proc(x: int) { number = x }

set_bool :: proc(x: bool) { number = 1 if x else 0 }

set :: proc{set_int, set_bool}

// @Verif ensures number == 1
by_group :: proc() { set(3); set(true) }

set_any :: proc(x: $T, times := 2) { number = int(x) * times }

// @Verif ensures number == 8
by_generic :: proc() { set_any(u8(4)) }

// @Verif ensures number == 12
by_default :: proc() { set_any(x = 4, times = 3) }

// @Verif ensures number == 5
deferred :: proc() { defer number = 5; number = 3 }

fill :: proc(a: []int, x: int) { a[0] = x }

// @Verif ensures cells[0] == 3 && cells[1] == old(cells[1])
fills :: proc() { fill(cells[:], 3) }

// @Verif requires len(a) > 0
// @Verif ensures a[0] == old(a[0])
writes_cells :: proc(a: []int) { cells[0] = 1 }

// @Verif ensures both.a == x && both.b == y && result == x
swap_in :: proc(x, y: int) -> int { both.a, both.b = x, y; return both.a }

// @Verif ensures both.a == old(both.b) && both.b == old(both.a)
swapped :: proc() { both.a, both.b = both.b, both.a }

outer :: proc() -> int {
	inner :: proc() -> int { number = 4; return number }
	number := 7
	return inner() + number
}

// @Verif ensures result == 11 && number == 4
by_nested :: proc() -> int { return outer() }
