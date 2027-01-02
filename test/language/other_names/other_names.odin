package other_names
import "core:math"
import "core:math/bits"
import "base:intrinsics"
Small :: u8
clamp :: proc(x: int) -> int { return 7 }

// abs, count_ones and the others of Odin can have another name, here and in core:math and core:math/bits. clamp is only what this file says.
most :: max
ones :: intrinsics.count_ones

// @Verif requires x != min(int)
// @Verif ensures result >= 0 && (result == x || result == -x)
by_math :: proc(x: int) -> int { return math.abs(x) }

// @Verif ensures result == 7
mine :: proc(x: int) -> int { return clamp(x) }

// @Verif ensures result >= a && result >= b
larger :: proc(a, b: int) -> int { return most(a, b) }

// @Verif ensures x == 7 ==> result == 3
count :: proc(x: u8) -> u8 { return ones(x) }

// @Verif ensures x == 7 ==> result == 3
count_2 :: proc(x: u32) -> u32 { return bits.count_ones(x) }

// @Verif ensures bits.byte_swap(result) == x
turned :: proc(x: u32) -> u32 { return bits.byte_swap(x) }

// @Verif ensures ones(x) == bits.count_ones(x) && math.abs(result) == x
in_clauses :: proc(x: u8) -> u8 { return x }

// @Verif requires x >= 0 && x < 256 ensures int(result) == x
type_alias :: proc(x: int) -> Small { return Small(x) }

// @Verif ensures result == most(a, 3)
most_of :: proc(a: int) -> int { return a if a > 3 else 3 }

// One's own procedures can have a second name too, and that one another one.
// @Verif ensures result == len(a)
length :: proc(a: []int) -> int { return len(a) }
size :: length
number :: size

// @Verif requires len(a) + len(b) < 100
// @Verif ensures result == len(a) + len(b) && number(a) == size(a)
both :: proc(a, b: []int) -> int { return size(a) + number(b) }

// This size is another one.
// @Verif ensures result == size
with_a_size :: proc(size: int) -> int { return size }

main :: proc() {
	assert(both({1}, {2, 3}) == 3 && with_a_size(4) == 4)
	assert(by_math(-3) == 3 && mine(1) == 7 && larger(2, 3) == 3 && count(7) == 3 && count_2(7) == 3 && turned(1) == 1 << 24 && turned(turned(77)) == 77)
	assert(in_clauses(3) == 3 && type_alias(200) == 200 && most_of(1) == 3)
}
