package callers

import "core:bytes"
import "core:math"
import "core:strings"
import "core:unicode/utf8"

// @Verif ensures result
multibyte :: proc() -> bool {
	r, n := utf8.decode_rune_in_string("\xf0\x9f\x98\x80")
	return r == 0x1f600 && n == 4 && strings.rune_count("a\xc2\xa2") == 2
}

// @Verif ensures result
truncated :: proc() -> bool {
	return !utf8.full_rune_in_string("\xe2\x82") && !utf8.valid_string("\xe2\x82") &&
		strings.rune_count("\xe2\x82") == 2
}

// @Verif ensures result
surrogate :: proc() -> bool {
	r, n := utf8.decode_rune_in_string("\xed\xa0\x80")
	return r == 0xfffd && n == 1 && utf8.full_rune_in_string("\xed\xa0") && !utf8.valid_string("\xed\xa0\x80")
}

// @Verif ensures result
boundary :: proc() -> bool {
	return utf8.valid_string("\xf4\x8f\xbf\xbf") && !utf8.valid_string("\xf4\x90\x80\x80") &&
		!utf8.valid_string("\xe0\x80\x80") && !utf8.full_rune_in_string("")
}

// @Verif ensures result
negative_division :: proc() -> bool {
	q, r := math.floor_divmod(-7, 3)
	d, m := math.divmod(-7, 3)
	return d == -2 && m == -1 && q == -3 && r == 2 && math.floor_mod(7, -3) == -2
}

/* @Verif
requires b != nil && 0 <= b.off && b.off <= len(b.buf) && len(src) > 0
requires is_disjoint(src, b.buf)
modifies b
ensures result == old(src[0])
*/
first_appended :: proc(b: ^bytes.Buffer, src: []byte) -> byte {
	n, _ := bytes.buffer_write(b, src)
	return b.buf[len(b.buf)-n]
}

/* @Verif
requires b != nil && 0 <= b.off && b.off + 1 == len(b.buf) && len(dst) > 1
requires is_disjoint(dst, b.buf)
modifies b, dst
ensures result && dst[0] == old(b.buf[b.off]) && dst[1] == old(dst[1])
*/
short_read :: proc(b: ^bytes.Buffer, dst: []byte) -> bool {
	n, err := bytes.buffer_read(b, dst)
	return n == 1 && err == .None && bytes.buffer_is_empty(b)
}

main :: proc() {
	assert(multibyte())
	assert(truncated())
	assert(surrogate())
	assert(boundary())
	assert(negative_division())
	b: bytes.Buffer
	defer bytes.buffer_destroy(&b)
	data := []byte{17, 18}
	assert(first_appended(&b, data) == 17)
	_, _ = bytes.buffer_read_byte(&b)
	out := []byte{7, 8}
	assert(short_read(&b, out))
	assert(out[0] == 18 && out[1] == 8)
}
