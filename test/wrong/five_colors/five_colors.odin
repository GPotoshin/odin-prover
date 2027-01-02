// What is false about ../../five_colors. Nothing in here may be proved, except for two_others and set_all.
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

// 'last' can have the color x already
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
always_x_wrong :: proc(r: ^Region, p, q: int, refused: []Pair, colors: []int) {
	if r == nil do return
	x, y := two_others(refused[r.corner].a, refused[r.corner].b, colors[p])
	set_all(r.spokes, {x, y}, refused)
	always_x_wrong(r.behind, p, q, refused, colors)
	colors[r.corner] = x
	always_x_wrong(r.beside, r.corner, r.last, refused, colors)
}

// The spokes don't hear about the two colors, so one of them can have the color that the corner gets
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
nothing_kept_wrong :: proc(r: ^Region, p, q: int, refused: []Pair, colors: []int) {
	if r == nil do return
	x, y := two_others(refused[r.corner].a, refused[r.corner].b, colors[p])
	nothing_kept_wrong(r.behind, p, q, refused, colors)
	colors[r.corner] = x if colors[r.last] != x else y
	nothing_kept_wrong(r.beside, r.corner, r.last, refused, colors)
}

// p and q are connected, so they can't have the same color
/* @Verif
requires is_region(r, p, q) && len(refused) == len(colors)
requires forall x: int :: has(r, p, q, x) ==> 0 <= x && x < len(colors)
requires 0 <= colors[p] && colors[p] < 5 && 0 <= colors[q] && colors[q] < 5
ensures colors[p] == old(colors[p]) && colors[q] == old(colors[q])
ensures forall x in 0..<len(colors) :: !has(r, p, q, x) ==> colors[x] == old(colors[x]) && refused[x] == old(refused[x])
ensures forall x in 0..<len(colors) :: has(r, p, q, x) ==> 0 <= colors[x] && colors[x] < 5
ensures forall x in 0..<len(colors) :: is_in(border(r, p, q), x) && x != q ==> colors[x] != old(refused[x].a) && colors[x] != old(refused[x].b)
ensures forall x in 0..<len(colors), y in 0..<len(colors) :: connected(r, p, q, x, y) ==> colors[x] != colors[y]
*/
same_ends_wrong :: proc(r: ^Region, p, q: int, refused: []Pair, colors: []int) {
	if r == nil do return
	x, y := two_others(refused[r.corner].a, refused[r.corner].b, colors[p])
	set_all(r.spokes, {x, y}, refused)
	same_ends_wrong(r.behind, p, q, refused, colors)
	colors[r.corner] = x if colors[r.last] != x else y
	same_ends_wrong(r.beside, r.corner, r.last, refused, colors)
}

// The two regions at a corner have more than 'last' in common, so the second call changes what the first one did
/* @Verif
is_loose :: pred(r: ^Region, p, q: int) {
	p != q if r == nil else
	is_loose(r.behind, p, q) && is_loose(r.beside, r.corner, r.last) && begins_with(border(r.behind, p, q), r.spokes, r.last) &&
	!has(r.behind, p, q, r.corner)
}

requires is_loose(r, p, q) && len(refused) == len(colors)
requires forall x: int :: has(r, p, q, x) ==> 0 <= x && x < len(colors)
requires 0 <= colors[p] && colors[p] < 5 && 0 <= colors[q] && colors[q] < 5 && colors[p] != colors[q]
ensures colors[p] == old(colors[p]) && colors[q] == old(colors[q])
ensures forall x in 0..<len(colors) :: !has(r, p, q, x) ==> colors[x] == old(colors[x]) && refused[x] == old(refused[x])
ensures forall x in 0..<len(colors) :: has(r, p, q, x) ==> 0 <= colors[x] && colors[x] < 5
ensures forall x in 0..<len(colors) :: is_in(border(r, p, q), x) && x != q ==> colors[x] != old(refused[x].a) && colors[x] != old(refused[x].b)
ensures forall x in 0..<len(colors), y in 0..<len(colors) :: connected(r, p, q, x, y) ==> colors[x] != colors[y]
*/
two_in_common_wrong :: proc(r: ^Region, p, q: int, refused: []Pair, colors: []int) {
	if r == nil do return
	x, y := two_others(refused[r.corner].a, refused[r.corner].b, colors[p])
	set_all(r.spokes, {x, y}, refused)
	two_in_common_wrong(r.behind, p, q, refused, colors)
	colors[r.corner] = x if colors[r.last] != x else y
	two_in_common_wrong(r.beside, r.corner, r.last, refused, colors)
}

/* @Verif
// One corner inside of a triangle: all four are connected
four_connected :: pred(r: ^Region) {
	r != nil && r.corner == 2 && r.spokes != nil && r.spokes.first == 3 && r.spokes.rest == nil && r.last == 1 && r.beside == nil &&
	r.behind != nil && r.behind.corner == 3 && r.behind.spokes == nil && r.behind.last == 1 && r.behind.behind == nil && r.behind.beside == nil
}
needs_five_wrong :: lemma(r: ^Region, colors: []int) {
	requires four_connected(r) && is_region(r, 0, 1) && len(colors) == 4 && forall color in colors :: 0 <= color && color < 4
	ensures exists x in 0..<4, y in 0..<4 :: connected(r, 0, 1, x, y) && colors[x] == colors[y]
}
nothing_inside_wrong :: lemma(r: ^Region, p, q, x: int) {
	requires is_region(r, p, q) && has(r, p, q, x)
	ensures x == p || is_in(border(r, p, q), x)
}
nothing_to_color_wrong :: lemma(r: ^Region, p, q: int) {
	requires is_region(r, p, q) && r != nil && r.spokes != nil && r.beside != nil
	ensures 1 == 2
}
*/
