/* Five colors are enough for a planar graph, so that connected corners always have different ones.

C. Thomassen, Every planar graph is 5-choosable, 1994. He needs neither Euler's formula nor the chains of Kempe. What he shows is more, and that is why
his induction works: two neighbors on the border have their colors already, and every other corner on the border may refuse two colors.

Sides can be added to every planar graph until all of it consists of triangles, so this is about a part of the plane that is cut into triangles. It is
described by taking it apart. Behind the side p-q it is a Region:

- It is nothing, and there is only the side p-q.
- Or there is a next corner on the border after p. Going around this corner from p on, over one triangle after the other, there comes again a corner of
  the border: 'last'. The ones before are inside, they are the 'spokes'. What is behind the spokes is a smaller region on p-q, with the spokes on its
  border. And what is left on the other side of corner-last is a region too. */
package five_colors

Corners :: struct { first: int, rest: ^Corners }

Region :: struct {
	corner: int,
	spokes: ^Corners,
	last:   int,
	behind: ^Region, // on p-q
	beside: ^Region, // on corner-last
}

/* @Verif
is_in      :: pred(c: ^Corners, x: int) { c != nil && (c.first == x || is_in(c.rest, x)) }
joined     :: func(a, b: ^Corners) -> ^Corners { b if a == nil else &Corners{a.first, joined(a.rest, b)} }
is_once    :: pred(c: ^Corners) { c == nil || !is_in(c.rest, c.first) && is_once(c.rest) }
end        :: func(c: ^Corners) -> int { 0 if c == nil else c.first if c.rest == nil else end(c.rest) }

// c is the spokes, then last, and then what comes after
begins_with :: pred(c, spokes: ^Corners, last: int) {
	c != nil && (c.first == last if spokes == nil else c.first == spokes.first && begins_with(c.rest, spokes.rest, last))
}
after :: func(c, spokes: ^Corners) -> ^Corners { nil if c == nil else c.rest if spokes == nil else after(c.rest, spokes.rest) }

// The corners around the region, from the one after p to q
border :: func(r: ^Region, p, q: int) -> ^Corners {
	&Corners{q, nil} if r == nil else &Corners{r.corner, joined(border(r.beside, r.corner, r.last), after(border(r.behind, p, q), r.spokes))}
}
has :: pred(r: ^Region, p, q, x: int) { x == p || x == q if r == nil else has(r.behind, p, q, x) || has(r.beside, r.corner, r.last, x) }

is_region :: pred(r: ^Region, p, q: int) {
	p != q if r == nil else
	is_region(r.behind, p, q) && is_region(r.beside, r.corner, r.last) && begins_with(border(r.behind, p, q), r.spokes, r.last) &&
	!has(r.behind, p, q, r.corner) && forall x: int :: has(r.behind, p, q, x) && has(r.beside, r.corner, r.last, x) ==> x == r.last
}

connected :: pred(r: ^Region, p, q, x, y: int) {
	x == p && y == q || x == q && y == p if r == nil else
	connected(r.behind, p, q, x, y) || connected(r.beside, r.corner, r.last, x, y) ||
	x == r.corner && (y == p || is_in(r.spokes, y)) || y == r.corner && (x == p || is_in(r.spokes, x))
}
*/

// Lists
/* @Verif
in_joined :: lemma(a, b: ^Corners, x: int) { ensures is_in(joined(a, b), x) == (is_in(a, x) || is_in(b, x)) }
end_joined :: lemma(a, b: ^Corners) { ensures end(joined(a, b)) == (end(a) if b == nil else end(b)) }
joined_once :: lemma(a, b: ^Corners) {
	requires is_once(a) && is_once(b) && forall x: int :: is_in(a, x) ==> !is_in(b, x)
	ensures is_once(joined(a, b))
}
in_parts :: lemma(c, spokes: ^Corners, last, x: int) {
	requires begins_with(c, spokes, last)
	ensures is_in(c, x) == (is_in(spokes, x) || x == last || is_in(after(c, spokes), x))
}
end_after :: lemma(c, spokes: ^Corners, last: int) {
	requires begins_with(c, spokes, last)
	ensures end(c) == (last if after(c, spokes) == nil else end(after(c, spokes)))
}
parts_once :: lemma(c, spokes: ^Corners, last, x: int) {
	requires begins_with(c, spokes, last) && is_once(c)
	ensures is_once(after(c, spokes)) && !is_in(spokes, last) && !is_in(after(c, spokes), last)
	ensures is_in(spokes, x) ==> !is_in(after(c, spokes), x)
}
end_is_in :: lemma(c: ^Corners) { ensures c != nil ==> is_in(c, end(c)) }
*/

// Regions: no corner is twice on the border, and q is the last one there
/* @Verif
ends_are_in :: lemma(r: ^Region, p, q: int) { ensures has(r, p, q, p) && has(r, p, q, q) }
border_is_in :: lemma(r: ^Region, p, q, x: int) {
	requires is_region(r, p, q)
	ensures is_in(border(r, p, q), x) ==> has(r, p, q, x)
}
border_once :: lemma(r: ^Region, p, q: int) {
	requires is_region(r, p, q)
	ensures is_once(border(r, p, q)) && !is_in(border(r, p, q), p)
}
q_is_last :: lemma(r: ^Region, p, q: int) {
	requires is_region(r, p, q)
	ensures end(border(r, p, q)) == q && border(r, p, q) != nil
}
both_in :: lemma(r: ^Region, p, q: int) {
	requires is_region(r, p, q)
	ensures forall x, y: int :: connected(r, p, q, x, y) ==> has(r, p, q, x) && has(r, p, q, y)
}

// The two regions at a corner have only 'last' in common, and the spokes end inside
around_corner :: lemma(r: ^Region, p, q: int) {
	requires is_region(r, p, q) && r != nil
	ensures forall x: int :: has(r.behind, p, q, x) || has(r.beside, r.corner, r.last, x) ==> has(r, p, q, x)
	ensures has(r.behind, p, q, r.last) && is_in(border(r.behind, p, q), r.last) && r.last != p && r.corner != r.last && r.corner != p && r.corner != q
	ensures forall x: int :: is_in(r.spokes, x) ==> is_in(border(r.behind, p, q), x) && has(r.behind, p, q, x) && !has(r.beside, r.corner, r.last, x)
}
*/

// Euler's formula, so a region never has more than 3 n - 6 sides. Five corners that are all connected have 10, and that is too many.
/* @Verif
length  :: func(c: ^Corners) -> Zahl { 0 if c == nil else 1 + length(c.rest) }
corners :: func(r: ^Region) -> Zahl { 2 if r == nil else corners(r.behind) + corners(r.beside) - 1 }
sides   :: func(r: ^Region) -> Zahl { 1 if r == nil else sides(r.behind) + sides(r.beside) + length(r.spokes) + 1 }

length_joined :: lemma(a, b: ^Corners) { ensures length(joined(a, b)) == length(a) + length(b) }
length_after :: lemma(c, spokes: ^Corners, last: int) {
	requires begins_with(c, spokes, last)
	ensures length(c) == length(spokes) + 1 + length(after(c, spokes))
}
euler :: lemma(r: ^Region, p, q: int) {
	requires is_region(r, p, q)
	ensures sides(r) == 3 * corners(r) - 4 - length(border(r, p, q))
}
few_sides :: lemma(r: ^Region, p, q: int) {
	requires is_region(r, p, q) && r != nil
	ensures sides(r) <= 3 * corners(r) - 6
}
*/

Pair :: struct { a, b: int }

// Five colors, and three of them are refused: two are left
/* @Verif
ensures 0 <= x && x < y && y < 5
ensures x != a && x != b && x != c && y != a && y != b && y != c
*/
two_others :: proc(a, b, c: int) -> (x, y: int) {
	/* @Verif
	invariant x <= 3 && forall i in 0..<x :: i == a || i == b || i == c
	decreases 4 - x
	*/
	for x == a || x == b || x == c do x += 1
	y = x + 1
	/* @Verif
	invariant y <= 4 && forall i in 0..<y :: i == a || i == b || i == c || i == x
	decreases 5 - y
	*/
	for y == a || y == b || y == c do y += 1
	return
}

/* @Verif
requires forall x: int :: is_in(corners, x) ==> 0 <= x && x < len(refused)
ensures forall x in 0..<len(refused) :: refused[x] == (pair if is_in(corners, x) else old(refused[x]))
*/
set_all :: proc(corners: ^Corners, pair: Pair, refused: []Pair) {
	if corners == nil do return
	// @Verif assert is_in(corners, corners.first)
	refused[corners.first] = pair
	set_all(corners.rest, pair, refused)
}

/* Thomassen's theorem. The corner after p keeps two colors for itself, and the spokes may not take them. They are inside, so nothing was refused there
yet, and now they are on the border of the region behind. Afterwards only 'last' can have one of the two colors, and the corner takes the other one. */
/* @Verif
requires is_region(r, p, q) && len(refused) == len(colors)
requires forall x: int :: has(r, p, q, x) ==> 0 <= x && x < len(colors)
requires 0 <= colors[p] && colors[p] < 5 && 0 <= colors[q] && colors[q] < 5 && colors[p] != colors[q]
ensures colors[p] == old(colors[p]) && colors[q] == old(colors[q])
ensures forall x in 0..<len(colors) :: !has(r, p, q, x) ==> colors[x] == old(colors[x]) && refused[x] == old(refused[x])
ensures forall x in 0..<len(colors) :: has(r, p, q, x) ==> 0 <= colors[x] && colors[x] < 5
ensures forall x in 0..<len(colors) :: is_in(border(r, p, q), x) && x != q ==> colors[x] != old(refused[x].a) && colors[x] != old(refused[x].b)
ensures forall x in 0..<len(colors), y in 0..<len(colors) :: connected(r, p, q, x, y) ==> colors[x] != colors[y]
*/
color :: proc(r: ^Region, p, q: int, refused: []Pair, colors: []int) {
	if r == nil do return
	x, y := two_others(refused[r.corner].a, refused[r.corner].b, colors[p])
	set_all(r.spokes, {x, y}, refused)
	color(r.behind, p, q, refused, colors)
	colors[r.corner] = x if colors[r.last] != x else y
	color(r.beside, r.corner, r.last, refused, colors)
}

// The theorem about five colors, for the corners 0, 1, ..., n - 1
/* @Verif
requires is_region(r, p, q) && forall x: int :: has(r, p, q, x) ==> 0 <= x && x < n
ensures len(result) == n && forall color in result :: 0 <= color && color < 5
ensures forall x in 0..<n, y in 0..<n :: connected(r, p, q, x, y) ==> result[x] != result[y]
*/
five_colors :: proc(r: ^Region, p, q, n: int) -> []int {
	colors := make([]int, n)
	refused := make([]Pair, n)
	defer delete(refused)
	colors[q] = 1
	color(r, p, q, refused, colors)
	return colors
}
