// What is false about ../../three_colors. Nothing in here may be proved.
package three_colors

Diagonal :: struct { from, to: int }

/* @Verif
are_diagonals :: pred(diagonals: []Diagonal, n: int) { forall d in diagonals :: 0 <= d.from && d.from < d.to && d.to < n }
do_cross      :: pred(a, b, c, d: int) { a < c && c < b && b < d || c < a && a < d && d < b }
none_cross    :: pred(diagonals: []Diagonal) { forall d in diagonals, e in diagonals :: !do_cross(d.from, d.to, e.from, e.to) }
*/

// The sides of a triangle need three colors, without any diagonal
/* @Verif
requires n >= 0 && are_diagonals(diagonals, n) && none_cross(diagonals)
ensures len(result) == n
ensures forall color in result :: 0 <= color && color < 2
ensures forall i in 0..<n - 1 :: result[i] != result[i + 1]
ensures n > 1 ==> result[0] != result[n - 1]
*/
two_colors_wrong :: proc(diagonals: []Diagonal, n: int) -> []int {
	colors := make([]int, n)
	for &color, i in colors do color = i % 2
	return colors
}

// Four colors are enough for a square with both diagonals, so this is only true with three
/* @Verif
square_needs_five_wrong :: lemma(colors: []int) {
	requires len(colors) == 4 && (forall color in colors :: 0 <= color && color < 4)
	ensures exists i in 0..<4, j in i + 1..<4 :: colors[i] == colors[j]
}
crossing_wrong :: lemma(diagonals: []Diagonal) {
	requires len(diagonals) == 2 && diagonals[0] == {0, 2} && diagonals[1] == {1, 3}
	ensures none_cross(diagonals)
}
nothing_to_color_wrong :: lemma(diagonals: []Diagonal, n: int) {
	requires n > 3 && len(diagonals) > 1 && are_diagonals(diagonals, n) && none_cross(diagonals)
	ensures 1 == 2
}
*/

// Without 'none_cross' a diagonal can lead over m
/* @Verif
requires 0 <= l && l < r && r < len(colors)
requires are_diagonals(diagonals, len(colors))
requires forall d in diagonals :: !do_cross(l, r, d.from, d.to)
requires 0 <= colors[l] && colors[l] < 3 && 0 <= colors[r] && colors[r] < 3 && colors[l] != colors[r]
modifies colors[l + 1:r]
ensures forall d in diagonals :: l <= d.from && d.to <= r ==> colors[d.from] != colors[d.to]
*/
crossing_diagonals_wrong :: proc(diagonals: []Diagonal, colors: []int, l, r: int) {
	if r == l + 1 do return
	m := l + 1
	/* @Verif
	invariant m < r
	invariant m == l + 1 || (exists d in diagonals :: d.from == l && d.to == m)
	invariant forall d in diagonals[:k] :: d.from == l && d.to < r ==> d.to <= m
	*/
	for d, k in diagonals do if d.from == l && m < d.to && d.to < r do m = d.to
	colors[m] = 3 - colors[l] - colors[r]
	crossing_diagonals_wrong(diagonals, colors, l, m)
	crossing_diagonals_wrong(diagonals, colors, m, r)
}

// The nearest neighbor instead of the farthest one: the next diagonal from l leads over it
/* @Verif
requires 0 <= l && l < r && r < len(colors)
requires are_diagonals(diagonals, len(colors)) && none_cross(diagonals)
requires forall d in diagonals :: !do_cross(l, r, d.from, d.to)
requires 0 <= colors[l] && colors[l] < 3 && 0 <= colors[r] && colors[r] < 3 && colors[l] != colors[r]
modifies colors[l + 1:r]
ensures forall d in diagonals :: l <= d.from && d.to <= r ==> colors[d.from] != colors[d.to]
*/
nearest_neighbor_wrong :: proc(diagonals: []Diagonal, colors: []int, l, r: int) {
	if r == l + 1 do return
	colors[l + 1] = 3 - colors[l] - colors[r]
	nearest_neighbor_wrong(diagonals, colors, l + 1, r)
}

// A triangle needs one guard, and that is more than a quarter of its corners
/* @Verif
requires n >= 3
ensures 4 * len(result) <= n
ensures len(result) > 0
*/
quarter_wrong :: proc(n: int) -> [dynamic]int {
	result: [dynamic]int
	for corner := 0; corner + 2 < n; corner += 3 do append(&result, corner)
	return result
}
