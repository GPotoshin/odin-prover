package other_names
import "core:math"
import "core:math/bits"
import "base:intrinsics"
Small :: u8
ones :: intrinsics.count_ones

// @Verif ensures result == x
turned_wrong :: proc(x: u32) -> u32 { return bits.byte_swap(x) }

// @Verif ensures result == 7
by_math_wrong :: proc(x: int) -> int { return math.abs(x) }

// @Verif ensures result == ones(x) + 1
in_clauses_wrong :: proc(x: u8) -> u8 { return ones(x) }

// @Verif ensures int(result) == x
type_alias_wrong :: proc(x: int) -> Small { return Small(x) }

// @Verif ensures result == len(a)
length :: proc(a: []int) -> int { return len(a) }
size :: length

// @Verif ensures result == size(a) + 1
second_name_wrong :: proc(a: []int) -> int { return size(a) }

main :: proc() {
	assert(turned_wrong(1) != 1)
	assert(by_math_wrong(0) != 7)
	assert(in_clauses_wrong(0) != 1)
	assert(int(type_alias_wrong(256)) != 256)
}
