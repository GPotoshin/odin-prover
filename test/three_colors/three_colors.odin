/* Three colors are enough for a polygon with diagonals that don't cross, and so n / 3 guards see all of an art gallery.

V. Chvátal, A combinatorial theorem in plane geometry, 1975. The proof is the one of S. Fisk, A short proof of Chvátal's watchman
theorem, 1978. He cuts the polygon into triangles first. Here any diagonals will do, as long as they don't cross.

The corners are 0, 1, ..., n - 1 around the polygon. Two diagonals cross if one end of the second lies between the ends of the
first, and the other end outside of them. With a common end they don't cross. */
package three_colors

import "core:fmt"

Diagonal :: struct { from, to: int }

/* @Verif
are_diagonals :: pred(diagonals: []Diagonal, n: int) { forall d in diagonals :: 0 <= d.from && d.from < d.to && d.to < n }
do_cross      :: pred(a, b, c, d: int) { a < c && c < b && b < d || c < a && a < d && d < b }
none_cross    :: pred(diagonals: []Diagonal) { forall d in diagonals, e in diagonals :: !do_cross(d.from, d.to, e.from, e.to) }
*/

// That they don't cross is needed. With both diagonals of a square every two corners are connected, and two of them have the same color.
/* @Verif
square_needs_four :: lemma(colors: []int) {
	requires len(colors) == 4 && (forall color in colors :: 0 <= color && color < 3)
	ensures exists i in 0..<4, j in i + 1..<4 :: colors[i] == colors[j]
}
*/

/* The part of the polygon from l to r, whose ends have their colors already. Its corner m is the last one that l is connected with.
No diagonal leads over m: it would cross the one from l to m. So both sides of m can be colored on their own. */
/* @Verif
requires 0 <= l && l < r && r < len(colors)
requires are_diagonals(diagonals, len(colors)) && none_cross(diagonals)
requires forall d in diagonals :: !do_cross(l, r, d.from, d.to)
requires 0 <= colors[l] && colors[l] < 3 && 0 <= colors[r] && colors[r] < 3 && colors[l] != colors[r]
modifies colors[l + 1:r]
ensures forall i in l..=r :: 0 <= colors[i] && colors[i] < 3
ensures forall i in l..<r :: colors[i] != colors[i + 1]
ensures forall d in diagonals :: l <= d.from && d.to <= r ==> colors[d.from] != colors[d.to]
*/
color_between :: proc(diagonals: []Diagonal, colors: []int, l, r: int) {
	if r == l + 1 do return
	m := l + 1
	/* @Verif
	invariant m < r
	invariant m == l + 1 || (exists d in diagonals :: d.from == l && d.to == m)
	invariant forall d in diagonals[:k] :: d.from == l && d.to < r ==> d.to <= m
	*/
	for d, k in diagonals do if d.from == l && m < d.to && d.to < r do m = d.to
	colors[m] = 3 - colors[l] - colors[r]
	color_between(diagonals, colors, l, m)
	color_between(diagonals, colors, m, r)
}

// The theorem. The sides of the polygon are connections too, also the one from the last corner to the first.
/* @Verif
requires n >= 0 && are_diagonals(diagonals, n) && none_cross(diagonals)
ensures len(result) == n
ensures forall color in result :: 0 <= color && color < 3
ensures forall d in diagonals :: result[d.from] != result[d.to]
ensures forall i in 0..<n - 1 :: result[i] != result[i + 1]
ensures n > 1 ==> result[0] != result[n - 1]
*/
three_colors :: proc(diagonals: []Diagonal, n: int) -> []int {
	colors := make([]int, n)
	if n > 1 {
		colors[n - 1] = 1
		color_between(diagonals, colors, 0, n - 1)
	}
	return colors
}

/* The art gallery. If the diagonals cut the polygon into triangles then whoever stands in a corner sees all triangles of this corner.
Every triangle has a corner of each color, and one of the three colors isn't used more than n / 3 times. */
/* @Verif
connected :: pred(diagonals: []Diagonal, n, i, j: int) { j == i + 1 || i == 0 && j == n - 1 || (exists d in diagonals :: d.from == i && d.to == j) }

requires n >= 0 && are_diagonals(diagonals, n) && none_cross(diagonals)
ensures 3 * len(result) <= n
ensures forall guard in result :: 0 <= guard && guard < n
ensures forall a in 0..<n, b in a + 1..<n, c in b + 1..<n ::
	connected(diagonals, n, a, b) && connected(diagonals, n, b, c) && connected(diagonals, n, a, c) ==>
	(exists guard in result :: guard == a || guard == b || guard == c)
*/
guards :: proc(diagonals: []Diagonal, n: int) -> [dynamic]int {
	colors := three_colors(diagonals, n)
	defer delete(colors)
	counts: [3]int
	/* @Verif
	invariant counts[0] + counts[1] + counts[2] == k
	invariant forall c in 0..<3 :: counts[c] == count_equal(colors, c, 0, k)
	*/
	for color, k in colors do counts[color] += 1
	rarest := 0
	for color in 1..<3 do if counts[color] < counts[rarest] do rarest = color
	result: [dynamic]int
	/* @Verif
	invariant len(result) == count_equal(colors, rarest, 0, corner)
	invariant forall i in 0..<corner :: colors[i] == rarest ==> (exists guard in result :: guard == i)
	*/
	for color, corner in colors do if color == rarest do append(&result, corner)
	return result
}

main :: proc() {
	// Eight corners, cut into six triangles
	diagonals := []Diagonal{{0, 2}, {0, 5}, {2, 5}, {2, 4}, {5, 7}}
	colors := three_colors(diagonals, 8)
	watching := guards(diagonals, 8)
	fmt.println(colors, watching)
	for d in diagonals do assert(colors[d.from] != colors[d.to])
	assert(len(watching) == 2)
	assert(len(guards({}, 2)) == 0)
}
