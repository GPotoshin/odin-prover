package tables

// What is read from a constant table depends on the run of equal elements that the index is in.

Class :: enum u8 { Other, Digit, Letter }
Limits :: struct { low, high: int }

@(rodata)
classes := [256]Class{'0'..='9' = .Digit, 'A'..='Z' = .Letter, 'a'..='z' = .Letter}
@(rodata)
sizes := [256]u8{0..=0x7f = 1, 0xc2..=0xdf = 2, 0xe0..=0xef = 3, 0xf0..=0xf4 = 4}
@(rodata)
limits := [10]Limits{2 = {1, 5}, 3 = {1, 5}, 7 = {-3, 0}, 8 = {2, 2}, 9 = {0, 0}}
@(rodata)
primes := [12]int{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

// @Verif ensures (result == .Digit) == (c in '0'..='9') && (result == .Other ==> c < 'A' || c > 'z' || c in '['..='`')
class_of :: proc(c: u8) -> Class { return classes[c] }

// @Verif ensures result <= 4 && (result == 0) == (b in 0x80..<0xc2 || b > 0xf4)
size_of_first :: proc(b: u8) -> u8 { return sizes[b] }

// @Verif requires i in 0..<10
// @Verif ensures limits[i].low <= limits[i].high && result <= 5
width :: proc(i: int) -> int { return limits[i].high - limits[i].low if i != 7 else 0 }

// @Verif requires i in 0..<11
// @Verif ensures result > 0 && (i > 0 ==> result % 2 == 0)
gap :: proc(i: int) -> int { return primes[i + 1] - primes[i] }

// The index can be any type of number.
// @Verif requires i in -5..<2
// @Verif ensures result == (1 if i == -3 || i == -2 else 0)
with_i8 :: proc(i: i8) -> int { return limits[i + 5].low }

// A table of this procedure, and it is written to, so it isn't constant
// @Verif requires i in 0..<9 && j in 0..<9
// @Verif ensures result == (7 if i == j else 0 if i < 3 else 4)
written :: proc(i, j: int) -> int {
	table := [9]int{3..=8 = 4}
	table[j] = 7
	return table[i]
}

// In a loop, and in a forall of a clause
// @Verif ensures result in 0..=62 && forall k in 0..<12 :: primes[k] >= 2
count :: proc(text: []u8) -> (result: int) {
	for c in text { if result < 62 && classes[c] != .Other { result += 1 } }
	return
}

main :: proc() {
	assert(class_of('7') == .Digit && class_of('x') == .Letter && class_of('[') == .Other)
	assert(size_of_first(0x7f) == 1 && size_of_first(0xc1) == 0 && size_of_first(0xf4) == 4 && size_of_first(0xff) == 0)
	assert(width(2) == 4 && width(0) == 0 && gap(0) == 1 && gap(10) == 6)
	assert(with_i8(-3) == 1 && with_i8(-1) == 0)
	assert(written(3, 3) == 7 && written(3, 4) == 4 && written(0, 1) == 0)
	assert(count({'a', ' ', '1'}) == 2)
}
