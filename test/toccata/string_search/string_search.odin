package string_search

// String search (Why3 gallery, examples/string_search.mlw): the naive search, and one that jumps ahead with a bad shift
// table. Why3 writes 'matches pat text p' with 'substring text p (length pat) == pat'; here it says the same character by
// character.
//
// The Why3 'bad_shift_table' is a record with the pattern and a map from characters to shifts, with an invariant that
// keeps the map small. A 1prover struct cannot hold a string, so the pattern and the table are two parameters, and the
// table is an array of 256 shifts where 0 means "not in the pattern" (Why3's map has entries only for the characters of
// the pattern, all of them at least 1).

/* @Verif
// The pattern is at p in the text
@(opaque)
matches :: pred(pat, text: string, p: Zahl) -> bool {
	0 <= p && p <= len(text) - len(pat) && forall k in 0..<len(pat) :: text[p + k] == pat[k]
}

mismatch :: lemma(pat, text: string, j, k: Zahl) {
	requires 0 <= j && 0 <= k && k < len(pat) && j+k < len(text)
	requires pat[k] != text[j+k]
	ensures !matches(pat, text, j)
}

skipped :: lemma(pat, text: string, i, step: Zahl, c: u8) {
	requires 0 <= i && i + len(pat) < len(text) && 0 < step && step <= len(pat) + 1
	requires c == text[i + len(pat)]
	requires forall j in i+1..<i+step :: pat[len(pat) - (j - i)] != c
	use forall j in i+1..<i+step :: mismatch(pat, text, j, i + len(pat) - j)
	ensures forall j in i+1..<i+step :: !matches(pat, text, j)
}
*/

// Module Occurs: does the pattern start at p?
// @Verif requires 0 <= p && p <= len(text) - len(pat)
// @Verif ensures result == matches(pat, text, p)
occurs :: proc(pat, text: string, p: int) -> bool {
	m := len(pat)
	/* @Verif
	invariant forall k in 0..<i :: text[p + k] == pat[k]
	*/
	for i in 0..<m {
		if text[p + i] != pat[i] do return false
	}
	return true
}

// Module Naive, search1: try every place
/* @Verif
requires len(pat) <= len(text)
ensures -1 <= result && result <= len(text) - len(pat)
ensures result == -1 ==> forall j in 0..<len(text) - len(pat) + 1 :: !matches(pat, text, j)
ensures result != -1 ==> matches(pat, text, result)
*/
search1 :: proc(pat, text: string) -> int {
	m := len(pat)
	n := len(text)
	/* @Verif
	invariant forall j in 0..<i :: !matches(pat, text, j)
	*/
	for i in 0..<n - m + 1 {
		if occurs(pat, text, i) do return i
	}
	return -1
}

// Module Naive, search2: the same with a comparison of the two substrings at once
/* @Verif
requires len(pat) <= len(text)
ensures -1 <= result && result <= len(text) - len(pat)
ensures result == -1 ==> forall j in 0..<len(text) - len(pat) + 1 :: !matches(pat, text, j)
ensures result != -1 ==> matches(pat, text, result)
*/
search2 :: proc(pat, text: string) -> int {
	m := len(pat)
	n := len(text)
	/* @Verif
	invariant forall j in 0..<i :: !matches(pat, text, j)
	*/
	for i in 0..<n - m + 1 {
		part := text[i:i + m]
		// @Verif assert forall k in 0..<m :: part[k] == text[i+k]
		if part == pat do return i
		// @Verif assert !matches(pat, text, i)
	}
	return -1
}

// Module BadShiftTable, make_table: for every character of the pattern, how far the pattern can move when that character
// of the text is seen at its end and does not match.
// @Verif requires len(pat) < max(int)
// @Verif ensures forall c in 0..<256 :: 0 <= result[c] && result[c] <= len(pat)
make_table :: proc(pat: string) -> [256]int {
	sht: [256]int
	/* @Verif
	invariant forall c in 0..<256 :: 0 <= sht[c] && sht[c] <= len(pat)
	*/
	for i in 0..<len(pat) {
		sht[pat[i]] = len(pat) - i
	}
	return sht
}

// Module BadShiftTable, search: after a failed comparison, the character one past the pattern says how far to go.
/* @Verif
requires len(pat) <= len(text) && len(pat) < max(int)
// The invariant Why3 puts on the table: the shifts of the characters that are in the pattern, and nothing about the others
requires forall c in 0..<256 :: 0 <= sht[c] && sht[c] <= len(pat) + 1
requires forall c in 0..<256 :: sht[c] != 0 ==> forall j in 1..<sht[c] :: int(pat[len(pat) - j]) != c
requires forall c in 0..<256 :: sht[c] == 0 ==> forall j in 0..<len(pat) :: int(pat[j]) != c
ensures -1 <= result && result <= len(text) - len(pat)
ensures result == -1 ==> forall j in 0..<len(text) - len(pat) + 1 :: !matches(pat, text, j)
ensures result != -1 ==> matches(pat, text, result)
*/
search :: proc(pat, text: string, sht: [256]int) -> int {
	m := len(pat)
	n := len(text)
	i := 0
	/* @Verif
	invariant 0 <= i && i <= n
	invariant forall j in 0..<i :: j <= n - m ==> !matches(pat, text, j)
	decreases n - m - i
	*/
	for i <= n - m {
		if occurs(pat, text, i) do return i
		if i == n - m do break
		c := text[i + m]
		step := sht[c] if sht[c] > 0 else m + 1
		// @Verif assert forall k in 1..<step :: pat[m - k] != c
		// @Verif assert forall j in i+1..<i+step :: pat[m - (j - i)] != c
		// @Verif use skipped(pat, text, i, step, c)
		i += step
	}
	return -1
}
