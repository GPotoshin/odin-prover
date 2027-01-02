package red_black_colors

Color :: enum { Black, Red }

Node :: struct {
	key:    int,
	color:  Color,
	left:   ^Node `verif:"heap"`,
	right:  ^Node `verif:"heap"`,
	parent: ^Node `verif:"heap"`,
}

Tree :: struct { root, sentinel: ^Node }

/* @Verif
// What hangs under 'up' at x: a search tree between low and high, no red node has a red child, and every way down to an end has the same number of black nodes.
below :: pred(x, up, end: ^Node, low, high: int, blacks: Zahl) {
	blacks == 0 if x == end else
	x != nil && x.parent == up && low < x.key && x.key < high &&
	below(x.left, x, end, low, x.key, blacks - 1 if x.color == .Black else blacks) &&
	below(x.right, x, end, x.key, high, blacks - 1 if x.color == .Black else blacks) &&
	(x.color == .Red ==> x.left != nil && x.left.color == .Black && x.right != nil && x.right.color == .Black)
}

// The same about everything else in the tree, if what is at z has keys between low and high and 'blacks' black nodes on each way down.
above :: pred(z, up, end, root: ^Node, low, high: int, blacks: Zahl) {
	root == z && low == min(int) && high == max(int) if up == end else
	up != nil && up.parent != nil && (up.color == .Red ==> up.parent != end && up.parent.color == .Black) && (
		z == up.left && up.key == high && (exists top: int :: below(up.right, up, end, high, top, blacks) && high < top && above(up, up.parent, end, root, low, top, blacks + 1 if up.color == .Black else blacks)) &&
			(up.color == .Red ==> up.right != nil && up.right.color == .Black) ||
		z == up.right && up.key == low && (exists bottom: int :: below(up.left, up, end, bottom, low, blacks) && bottom < low && above(up, up.parent, end, root, bottom, high, blacks + 1 if up.color == .Black else blacks)) &&
			(up.color == .Red ==> up.left != nil && up.left.color == .Black))
}

// Where the key of a node is, if it isn't the end
within :: pred(n, end: ^Node, low, high: int) { n == end || low < n.key && n.key < high }
beside :: pred(n, end: ^Node, low, high: int) { n == end || n.key <= low || high <= n.key }

// Like 'below', but a red x can have red children: it gets black in the end.
hangs :: pred(x, up, end: ^Node, low, high: int, blacks: Zahl) {
	blacks == 0 if x == end else
	x != nil && x.parent == up && low < x.key && x.key < high &&
	below(x.left, x, end, low, x.key, blacks - 1 if x.color == .Black else blacks) &&
	below(x.right, x, end, x.key, high, blacks - 1 if x.color == .Black else blacks)
}

not_negative :: lemma(x, up, end: ^Node, low, high: int, blacks: Zahl) {
	requires below(x, up, end, low, high, blacks)
	ensures blacks >= 0
}

inside :: lemma(x, up, end, n: ^Node, low, high: int, blacks: Zahl) {
	requires below(x, up, end, low, high, blacks) && visits(below(x, up, end, low, high, blacks), n) && end != nil
	ensures n == end || n != nil && low < n.key && n.key < high
}
outside :: lemma(z, up, end, root, n: ^Node, low, high: int, blacks: Zahl) {
	requires above(z, up, end, root, low, high, blacks) && visits(above(z, up, end, root, low, high, blacks), n) && low < high && end != nil
	ensures n == end || n != nil && (n.key <= low || n.key >= high)
}
// If it isn't the root itself, then the root is one of the nodes above
root_above :: lemma(z, up, end, root: ^Node, low, high: int, blacks: Zahl) {
	requires above(z, up, end, root, low, high, blacks) && up != end && low < high && end != nil
	ensures root != end && root != nil && (root.key <= low || high <= root.key)
}
closed :: lemma(z, up, end, root: ^Node, low, high: int, blacks: Zahl) {
	requires above(z, up, end, root, low, high, blacks) && below(z, up, end, low, high, blacks) && low < high && end != nil && end.color == .Black
	requires z.color == .Red && up != end ==> up.color == .Black
	ensures exists n: Zahl :: below(root, end, end, min(int), max(int), n)
}
*/

/* @Verif
requires t != nil && t.sentinel != nil && x != nil && x != t.sentinel && x.parent != nil && x.parent != x
requires x.right != nil && x.right != t.sentinel && x.right != x && x.right != x.parent && x.right.left != nil && x.right.left != x && x.right.left != x.right
requires x.right.left == t.sentinel || x.right.left != x.parent
ensures t.sentinel == old(t.sentinel) && t.root == (old(x.right) if old(x.parent) == t.sentinel else old(t.root))
ensures x.right == old(x.right.left) && x.parent == old(x.right) && old(x.right).left == x && old(x.right).parent == old(x.parent)
ensures old(x.right.left) != t.sentinel ==> old(x.right.left).parent == x
ensures old(x.parent) != t.sentinel ==> old(x.parent).left == (old(x.right) if old(x.parent.left) == x else old(x.parent.left))
ensures old(x.parent) != t.sentinel ==> old(x.parent).right == (old(x.right) if old(x.parent.left) != x else old(x.parent.right))
ensures forall n: ^Node :: n.key == old(n.key) && n.color == old(n.color)
ensures forall n: ^Node :: n != nil && n != x && n != old(x.right) && (n != old(x.parent) || n == t.sentinel) ==> n.left == old(n.left) && n.right == old(n.right)
ensures forall n: ^Node :: n != nil && n != x && n != old(x.right) && (n != old(x.right.left) || n == t.sentinel) ==> n.parent == old(n.parent)
ensures x.left == old(x.left) && old(x.right).right == old(x.right.right)
ensures forall lo, hi: int, n: Zahl :: old(above(x, x.parent, t.sentinel, t.root, lo, hi, n)) && within(x, t.sentinel, lo, hi) && within(old(x.right), t.sentinel, lo, hi) && within(x.right, t.sentinel, lo, hi) ==> // the place stays
	above(old(x.right), old(x.parent), t.sentinel, t.root, lo, hi, n)
ensures forall n: Zahl :: old(below(x.right.left, x.right, t.sentinel, x.key, x.right.key, n)) && beside(old(x.parent), t.sentinel, x.key, old(x.right).key) ==> // and so does what changes its parent
	below(x.right, x, t.sentinel, x.key, old(x.right).key, n)
ensures forall z, up: ^Node, lo, hi: int, n: Zahl :: old(below(z, up, t.sentinel, lo, hi, n)) && beside(x, t.sentinel, lo, hi) && beside(old(x.right), t.sentinel, lo, hi) && beside(x.right, t.sentinel, lo, hi) && beside(old(x.parent), t.sentinel, lo, hi) ==> // and every other part
	below(z, up, t.sentinel, lo, hi, n)
ensures old(x.parent) != t.sentinel ==> forall z, up: ^Node, lo, hi: int, n: Zahl :: old(above(z, up, t.sentinel, t.root, lo, hi, n)) && within(x, t.sentinel, lo, hi) && within(old(x.right), t.sentinel, lo, hi) && within(x.right, t.sentinel, lo, hi) && within(old(x.parent), t.sentinel, lo, hi) ==> // and what is above it
	above(z, up, t.sentinel, t.root, lo, hi, n)
*/
rotate_left :: proc(t: ^Tree, x: ^Node) {
	y := x.right
	x.right = y.left
	if y.left != t.sentinel {
		y.left.parent = x
	}
	y.parent = x.parent
	if x.parent == t.sentinel {
		t.root = y
	} else if x == x.parent.left {
		x.parent.left = y
	} else {
		x.parent.right = y
	}
	y.left = x
	x.parent = y
	/* @Verif
	assert forall z, up: ^Node, lo, hi: int, n: Zahl :: old(below(z, up, t.sentinel, lo, hi, n)) && beside(x, t.sentinel, lo, hi) && beside(old(x.right), t.sentinel, lo, hi) && beside(x.right, t.sentinel, lo, hi) && beside(old(x.parent), t.sentinel, lo, hi) ==>
		below(z, up, t.sentinel, lo, hi, n)
	assert old(x.parent) != t.sentinel ==> forall z, up: ^Node, lo, hi: int, n: Zahl :: old(above(z, up, t.sentinel, t.root, lo, hi, n)) && within(x, t.sentinel, lo, hi) && within(old(x.right), t.sentinel, lo, hi) && within(x.right, t.sentinel, lo, hi) && within(old(x.parent), t.sentinel, lo, hi) ==>
		above(z, up, t.sentinel, t.root, lo, hi, n)
	*/
}

/* @Verif
requires t != nil && t.sentinel != nil && x != nil && x != t.sentinel && x.parent != nil && x.parent != x
requires x.left != nil && x.left != t.sentinel && x.left != x && x.left != x.parent && x.left.right != nil && x.left.right != x && x.left.right != x.left
requires x.left.right == t.sentinel || x.left.right != x.parent
ensures t.sentinel == old(t.sentinel) && t.root == (old(x.left) if old(x.parent) == t.sentinel else old(t.root))
ensures x.left == old(x.left.right) && x.parent == old(x.left) && old(x.left).right == x && old(x.left).parent == old(x.parent)
ensures old(x.left.right) != t.sentinel ==> old(x.left.right).parent == x
ensures old(x.parent) != t.sentinel ==> old(x.parent).left == (old(x.left) if old(x.parent.left) == x else old(x.parent.left))
ensures old(x.parent) != t.sentinel ==> old(x.parent).right == (old(x.left) if old(x.parent.left) != x else old(x.parent.right))
ensures forall n: ^Node :: n.key == old(n.key) && n.color == old(n.color)
ensures forall n: ^Node :: n != nil && n != x && n != old(x.left) && (n != old(x.parent) || n == t.sentinel) ==> n.left == old(n.left) && n.right == old(n.right)
ensures forall n: ^Node :: n != nil && n != x && n != old(x.left) && (n != old(x.left.right) || n == t.sentinel) ==> n.parent == old(n.parent)
ensures x.right == old(x.right) && old(x.left).left == old(x.left.left)
ensures forall lo, hi: int, n: Zahl :: old(above(x, x.parent, t.sentinel, t.root, lo, hi, n)) && within(x, t.sentinel, lo, hi) && within(old(x.left), t.sentinel, lo, hi) && within(x.left, t.sentinel, lo, hi) ==> // the place stays
	above(old(x.left), old(x.parent), t.sentinel, t.root, lo, hi, n)
ensures forall n: Zahl :: old(below(x.left.right, x.left, t.sentinel, x.left.key, x.key, n)) && beside(old(x.parent), t.sentinel, old(x.left).key, x.key) ==> // and so does what changes its parent
	below(x.left, x, t.sentinel, old(x.left).key, x.key, n)
ensures forall z, up: ^Node, lo, hi: int, n: Zahl :: old(below(z, up, t.sentinel, lo, hi, n)) && beside(x, t.sentinel, lo, hi) && beside(old(x.left), t.sentinel, lo, hi) && beside(x.left, t.sentinel, lo, hi) && beside(old(x.parent), t.sentinel, lo, hi) ==> // and every other part
	below(z, up, t.sentinel, lo, hi, n)
ensures old(x.parent) != t.sentinel ==> forall z, up: ^Node, lo, hi: int, n: Zahl :: old(above(z, up, t.sentinel, t.root, lo, hi, n)) && within(x, t.sentinel, lo, hi) && within(old(x.left), t.sentinel, lo, hi) && within(x.left, t.sentinel, lo, hi) && within(old(x.parent), t.sentinel, lo, hi) ==> // and what is above it
	above(z, up, t.sentinel, t.root, lo, hi, n)
*/
rotate_right :: proc(t: ^Tree, x: ^Node) {
	y := x.left
	x.left = y.right
	if y.right != t.sentinel {
		y.right.parent = x
	}
	y.parent = x.parent
	if x.parent == t.sentinel {
		t.root = y
	} else if x == x.parent.left {
		x.parent.left = y
	} else {
		x.parent.right = y
	}
	y.right = x
	x.parent = y
	/* @Verif
	assert forall z, up: ^Node, lo, hi: int, n: Zahl :: old(below(z, up, t.sentinel, lo, hi, n)) && beside(x, t.sentinel, lo, hi) && beside(old(x.left), t.sentinel, lo, hi) && beside(x.left, t.sentinel, lo, hi) && beside(old(x.parent), t.sentinel, lo, hi) ==>
		below(z, up, t.sentinel, lo, hi, n)
	assert old(x.parent) != t.sentinel ==> forall z, up: ^Node, lo, hi: int, n: Zahl :: old(above(z, up, t.sentinel, t.root, lo, hi, n)) && within(x, t.sentinel, lo, hi) && within(old(x.left), t.sentinel, lo, hi) && within(x.left, t.sentinel, lo, hi) && within(old(x.parent), t.sentinel, lo, hi) ==>
		above(z, up, t.sentinel, t.root, lo, hi, n)
	*/
}

// The cases hold for any limits and any number of black nodes that fit, so these are only there for the proof.
// @Verif witness low, high: int
// @Verif witness blacks: Zahl

/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red && z.parent.color == .Red
requires low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
requires y.color == .Red && (z.parent == z.parent.parent.left && y == z.parent.parent.right || z.parent == z.parent.parent.right && y == z.parent.parent.left)
ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)
ensures result != nil && result != t.sentinel && result.color == .Red && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
*/
recolor :: proc(t: ^Tree, z, y: ^Node) -> ^Node {
	p, g := z.parent, z.parent.parent
	/* @Verif
	assert p == g.left ==> exists lo, hi: int :: lo < p.key && p.key < g.key && g.key < hi && above(g, g.parent, t.sentinel, t.root, lo, hi, blacks + 1) && below(p.left, p, t.sentinel, lo, p.key, blacks) && below(p.right, p, t.sentinel, p.key, g.key, blacks) && below(y, g, t.sentinel, g.key, hi, blacks)
	assert p == g.right ==> exists lo, hi: int :: lo < g.key && g.key < p.key && p.key < hi && above(g, g.parent, t.sentinel, t.root, lo, hi, blacks + 1) && below(y, g, t.sentinel, lo, g.key, blacks) && below(p.left, p, t.sentinel, g.key, p.key, blacks) && below(p.right, p, t.sentinel, p.key, hi, blacks)
	*/
	p.color = .Black
	y.color = .Black
	g.color = .Red
	/* @Verif
	assert p == g.left ==> exists lo, hi: int :: lo < p.key && p.key < g.key && g.key < hi && above(g, g.parent, t.sentinel, t.root, lo, hi, blacks + 1) && below(p, g, t.sentinel, lo, g.key, blacks + 1) && below(y, g, t.sentinel, g.key, hi, blacks + 1)
	assert p == g.right ==> exists lo, hi: int :: lo < g.key && g.key < p.key && p.key < hi && above(g, g.parent, t.sentinel, t.root, lo, hi, blacks + 1) && below(y, g, t.sentinel, lo, g.key, blacks + 1) && below(p, g, t.sentinel, g.key, hi, blacks + 1)
	*/
	return g
}

/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red && z.parent.color == .Red
requires low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
requires z == z.parent.right && z.parent == z.parent.parent.left && z.parent.parent.right.color == .Black
ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)
ensures result != nil && result != t.sentinel && result.color == .Red && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result == result.parent.left && result.parent == result.parent.parent.left && result.parent.color == .Red && result.parent.parent.right.color == .Black
*/
inner_left :: proc(t: ^Tree, z: ^Node) -> ^Node {
	p, g := z.parent, z.parent.parent
	// @Verif assert exists lo, hi: int :: lo < p.key && z.key < hi && above(p, g, t.sentinel, t.root, lo, hi, blacks) && below(p.left, p, t.sentinel, lo, p.key, blacks) && below(z.right, z, t.sentinel, z.key, hi, blacks) && below(z.left, z, t.sentinel, p.key, z.key, blacks)
	rotate_left(t, p)
	/* @Verif
	assert below(p.right, p, t.sentinel, p.key, z.key, blacks)
	assert exists lo, hi: int :: lo < p.key && z.key < hi && above(z, g, t.sentinel, t.root, lo, hi, blacks) && below(p.left, p, t.sentinel, lo, p.key, blacks) && below(z.right, z, t.sentinel, z.key, hi, blacks)
	assert exists lo, hi: int :: lo < p.key && z.key < hi && above(z, g, t.sentinel, t.root, lo, hi, blacks) && below(p, z, t.sentinel, lo, z.key, blacks) && below(z.right, z, t.sentinel, z.key, hi, blacks)
	*/
	return p
}

/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red && z.parent.color == .Red
requires low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
requires z == z.parent.left && z.parent == z.parent.parent.right && z.parent.parent.left.color == .Black
ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)
ensures result != nil && result != t.sentinel && result.color == .Red && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result == result.parent.right && result.parent == result.parent.parent.right && result.parent.color == .Red && result.parent.parent.left.color == .Black
*/
inner_right :: proc(t: ^Tree, z: ^Node) -> ^Node {
	p, g := z.parent, z.parent.parent
	// @Verif assert exists lo, hi: int :: lo < z.key && p.key < hi && above(p, g, t.sentinel, t.root, lo, hi, blacks) && below(p.right, p, t.sentinel, p.key, hi, blacks) && below(z.left, z, t.sentinel, lo, z.key, blacks) && below(z.right, z, t.sentinel, z.key, p.key, blacks)
	rotate_right(t, p)
	/* @Verif
	assert below(p.left, p, t.sentinel, z.key, p.key, blacks)
	assert exists lo, hi: int :: lo < z.key && p.key < hi && above(z, g, t.sentinel, t.root, lo, hi, blacks) && below(p.right, p, t.sentinel, p.key, hi, blacks) && below(z.left, z, t.sentinel, lo, z.key, blacks)
	assert exists lo, hi: int :: lo < z.key && p.key < hi && above(z, g, t.sentinel, t.root, lo, hi, blacks) && below(p, z, t.sentinel, z.key, hi, blacks) && below(z.left, z, t.sentinel, lo, z.key, blacks)
	*/
	return p
}

/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red && z.parent.color == .Red
requires low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
requires z == z.parent.left && z.parent == z.parent.parent.left && z.parent.parent.right.color == .Black
ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)
ensures result != nil && result != t.sentinel && result.color == .Red && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result.parent.color == .Black
*/
outer_left :: proc(t: ^Tree, z: ^Node) -> ^Node {
	p, g := z.parent, z.parent.parent
	b, y := p.right, g.right
	p.color = .Black
	g.color = .Red
	// @Verif assert exists top: int :: g.key < top && below(y, g, t.sentinel, g.key, top, blacks) && above(g, g.parent, t.sentinel, t.root, low, top, blacks + 1)
	rotate_right(t, g)
	/* @Verif
	assert below(b, g, t.sentinel, p.key, g.key, blacks)
	assert exists top: int :: g.key < top && below(y, g, t.sentinel, g.key, top, blacks) && above(p, p.parent, t.sentinel, t.root, low, top, blacks + 1)
	assert exists top: int :: p.key < top && below(g, p, t.sentinel, p.key, top, blacks) && above(p, p.parent, t.sentinel, t.root, low, top, blacks + 1)
	assert above(z, p, t.sentinel, t.root, low, high, blacks) && below(z, p, t.sentinel, low, high, blacks)
	*/
	return z
}

/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red && z.parent.color == .Red
requires low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
requires z == z.parent.right && z.parent == z.parent.parent.right && z.parent.parent.left.color == .Black
ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)
ensures result != nil && result != t.sentinel && result.color == .Red && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result.parent.color == .Black
*/
outer_right :: proc(t: ^Tree, z: ^Node) -> ^Node {
	p, g := z.parent, z.parent.parent
	b, y := p.left, g.left
	p.color = .Black
	g.color = .Red
	// @Verif assert exists top: int :: top < g.key && below(y, g, t.sentinel, top, g.key, blacks) && above(g, g.parent, t.sentinel, t.root, top, high, blacks + 1)
	rotate_left(t, g)
	/* @Verif
	assert below(b, g, t.sentinel, g.key, p.key, blacks)
	assert exists top: int :: top < g.key && below(y, g, t.sentinel, top, g.key, blacks) && above(p, p.parent, t.sentinel, t.root, top, high, blacks + 1)
	assert exists top: int :: top < p.key && below(g, p, t.sentinel, top, p.key, blacks) && above(p, p.parent, t.sentinel, t.root, top, high, blacks + 1)
	assert above(z, p, t.sentinel, t.root, low, high, blacks) && below(z, p, t.sentinel, low, high, blacks)
	*/
	return z
}

// A new red node z is in the tree, and maybe its parent is red too. That is the only thing that can be wrong, and it is repaired on the way up.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red
requires exists low, high: int, blacks: Zahl :: low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
ensures t.sentinel == old(t.sentinel) && t.root.color == .Black
ensures exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n)
*/
insert_fixup :: proc(t: ^Tree, z: ^Node) {
	z := z
	/* @Verif
	invariant z != nil && z != t.sentinel && z.color == .Red && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
	invariant exists low, high: int, blacks: Zahl :: low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
	*/
	for z.parent.color == .Red {
		if z.parent == z.parent.parent.left {
			y := z.parent.parent.right
			if y.color == .Red {
				z = recolor(t, z, y)
			} else {
				if z == z.parent.right do z = inner_left(t, z)
				z = outer_left(t, z)
			}
		} else {
			y := z.parent.parent.left
			if y.color == .Red {
				z = recolor(t, z, y)
			} else {
				if z == z.parent.left do z = inner_right(t, z)
				z = outer_right(t, z)
			}
		}
	}
	// @Verif assert exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n)
	// @Verif assert exists n: Zahl :: t.root == t.sentinel || below(t.root.left, t.root, t.sentinel, min(int), t.root.key, n) && below(t.root.right, t.root, t.sentinel, t.root.key, max(int), n)
	t.root.color = .Black
	// @Verif assert exists n: Zahl :: t.root == t.sentinel || below(t.root.left, t.root, t.sentinel, min(int), t.root.key, n) && below(t.root.right, t.root, t.sentinel, t.root.key, max(int), n)
}

insert :: proc(t: ^Tree, key: int) {
	parent, x := t.sentinel, t.root
	for x != t.sentinel {
		parent = x
		if key == x.key do return
		x = x.left if key < x.key else x.right
	}
	z := new(Node)
	z^ = {key, .Red, t.sentinel, t.sentinel, parent}
	if parent == t.sentinel do t.root = z
	else if key < parent.key do parent.left = z
	else do parent.right = z
	insert_fixup(t, z)
}

// Both children of the sibling are black, so it can get red, and one black node is missing at their parent instead.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires w != nil && w.color == .Black && w.left.color == .Black && w.right.color == .Black && (x == x.parent.left && w == x.parent.right || x == x.parent.right && w == x.parent.left)
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result != nil && exists lo, hi: int, n: Zahl :: lo < hi && hangs(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n + 1)
*/
red_sibling :: proc(t: ^Tree, x, w: ^Node) -> ^Node {
	w.color = .Red
	return x.parent
}

// The sibling is red, so their parent is black: after the rotation the sibling is a black one.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.left && x.parent.right.color == .Red
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures x.parent == old(x.parent) && x == x.parent.left && x != t.root && x.color == .Black && x.parent.right.color == .Black
ensures low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
*/
turn_left :: proc(t: ^Tree, x: ^Node) {
	p := x.parent
	w := p.right
	/* @Verif
	assert w != t.sentinel && p.color == .Black
	assert exists top: int :: p.key < w.key && w.key < top && below(w.left, w, t.sentinel, p.key, w.key, blacks + 1) && below(w.right, w, t.sentinel, w.key, top, blacks + 1) && above(p, p.parent, t.sentinel, t.root, low, top, blacks + 2)
	*/
	w.color = .Black
	p.color = .Red
	// @Verif assert exists top: int :: p.key < w.key && w.key < top && below(w.left, w, t.sentinel, p.key, w.key, blacks + 1) && below(w.right, w, t.sentinel, w.key, top, blacks + 1) && above(p, p.parent, t.sentinel, t.root, low, top, blacks + 2)
	rotate_left(t, p)
	/* @Verif
	assert below(p.right, p, t.sentinel, p.key, w.key, blacks + 1)
	assert exists top: int :: w.key < top && below(w.right, w, t.sentinel, w.key, top, blacks + 1) && above(w, w.parent, t.sentinel, t.root, low, top, blacks + 2)
	assert above(p, w, t.sentinel, t.root, low, w.key, blacks + 1)
	assert below(x, p, t.sentinel, low, p.key, blacks)
	*/
}

// The sibling is red, so their parent is black: after the rotation the sibling is a black one.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.right && x.parent.left.color == .Red
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures x.parent == old(x.parent) && x == x.parent.right && x != t.root && x.color == .Black && x.parent.left.color == .Black
ensures low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
*/
turn_right :: proc(t: ^Tree, x: ^Node) {
	p := x.parent
	w := p.left
	/* @Verif
	assert w != t.sentinel && p.color == .Black
	assert exists top: int :: w.key < p.key && top < w.key && below(w.right, w, t.sentinel, w.key, p.key, blacks + 1) && below(w.left, w, t.sentinel, top, w.key, blacks + 1) && above(p, p.parent, t.sentinel, t.root, top, high, blacks + 2)
	*/
	w.color = .Black
	p.color = .Red
	// @Verif assert exists top: int :: w.key < p.key && top < w.key && below(w.right, w, t.sentinel, w.key, p.key, blacks + 1) && below(w.left, w, t.sentinel, top, w.key, blacks + 1) && above(p, p.parent, t.sentinel, t.root, top, high, blacks + 2)
	rotate_right(t, p)
	/* @Verif
	assert below(p.left, p, t.sentinel, w.key, p.key, blacks + 1)
	assert exists top: int :: top < w.key && below(w.left, w, t.sentinel, top, w.key, blacks + 1) && above(w, w.parent, t.sentinel, t.root, top, high, blacks + 2)
	assert above(p, w, t.sentinel, t.root, w.key, high, blacks + 1)
	assert below(x, p, t.sentinel, p.key, high, blacks)
	*/
}

// Only the nearer child of the sibling is red: after the rotation it is the other one.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.left && x.parent.right.color == .Black && x.parent.right.left.color == .Red && x.parent.right.right.color == .Black
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures x.parent == old(x.parent) && x == x.parent.left && x != t.root && x.color == .Black && x.parent.right.color == .Black && x.parent.right.right.color == .Red
ensures low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
*/
near_left :: proc(t: ^Tree, x: ^Node) {
	p, g := x.parent, x.parent.parent
	w := p.right
	n := w.left
	/* @Verif
	ghost m := blacks + 2 if p.color == .Black else blacks + 1
	assert p != t.sentinel && w != t.sentinel && n != t.sentinel && w.parent == p && n.parent == w
	assert exists top: int :: low < p.key && p.key < n.key && n.key < w.key && w.key < top && above(p, g, t.sentinel, t.root, low, top, m) && below(n.left, n, t.sentinel, p.key, n.key, blacks) && below(w.right, w, t.sentinel, w.key, top, blacks) && below(n.right, n, t.sentinel, n.key, w.key, blacks)
	*/
	n.color = .Black
	w.color = .Red
	// @Verif assert exists top: int :: low < p.key && p.key < n.key && n.key < w.key && w.key < top && above(p, g, t.sentinel, t.root, low, top, m) && below(n.left, n, t.sentinel, p.key, n.key, blacks) && below(w.right, w, t.sentinel, w.key, top, blacks) && below(n.right, n, t.sentinel, n.key, w.key, blacks)
	rotate_right(t, w)
	/* @Verif
	assert below(w.left, w, t.sentinel, n.key, w.key, blacks)
	assert exists top: int :: low < p.key && p.key < n.key && n.key < w.key && w.key < top && above(p, g, t.sentinel, t.root, low, top, m) && below(n.left, n, t.sentinel, p.key, n.key, blacks) && below(w.right, w, t.sentinel, w.key, top, blacks)
	assert exists top: int :: p.key < top && above(p, g, t.sentinel, t.root, low, top, m) && below(n, p, t.sentinel, p.key, top, blacks + 1)
	assert below(x, p, t.sentinel, low, p.key, blacks)
	*/
}

// Only the nearer child of the sibling is red: after the rotation it is the other one.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.right && x.parent.left.color == .Black && x.parent.left.right.color == .Red && x.parent.left.left.color == .Black
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures x.parent == old(x.parent) && x == x.parent.right && x != t.root && x.color == .Black && x.parent.left.color == .Black && x.parent.left.left.color == .Red
ensures low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
*/
near_right :: proc(t: ^Tree, x: ^Node) {
	p, g := x.parent, x.parent.parent
	w := p.left
	n := w.right
	/* @Verif
	ghost m := blacks + 2 if p.color == .Black else blacks + 1
	assert p != t.sentinel && w != t.sentinel && n != t.sentinel && w.parent == p && n.parent == w
	assert exists top: int :: p.key < high && n.key < p.key && w.key < n.key && top < w.key && above(p, g, t.sentinel, t.root, top, high, m) && below(n.right, n, t.sentinel, n.key, p.key, blacks) && below(w.left, w, t.sentinel, top, w.key, blacks) && below(n.left, n, t.sentinel, w.key, n.key, blacks)
	*/
	n.color = .Black
	w.color = .Red
	// @Verif assert exists top: int :: p.key < high && n.key < p.key && w.key < n.key && top < w.key && above(p, g, t.sentinel, t.root, top, high, m) && below(n.right, n, t.sentinel, n.key, p.key, blacks) && below(w.left, w, t.sentinel, top, w.key, blacks) && below(n.left, n, t.sentinel, w.key, n.key, blacks)
	rotate_left(t, w)
	/* @Verif
	assert below(w.right, w, t.sentinel, w.key, n.key, blacks)
	assert exists top: int :: p.key < high && n.key < p.key && w.key < n.key && top < w.key && above(p, g, t.sentinel, t.root, top, high, m) && below(n.right, n, t.sentinel, n.key, p.key, blacks) && below(w.left, w, t.sentinel, top, w.key, blacks)
	assert exists top: int :: top < p.key && above(p, g, t.sentinel, t.root, top, high, m) && below(n, p, t.sentinel, top, p.key, blacks + 1)
	assert below(x, p, t.sentinel, p.key, high, blacks)
	*/
}

// The farther child of the sibling is red: one rotation, and the missing black node is there.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.left && x.parent.right.color == .Black && x.parent.right.right.color == .Red
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result == t.root && result != nil && exists lo, hi: int, n: Zahl :: lo < hi && hangs(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n + 1)
*/
far_left :: proc(t: ^Tree, x: ^Node) -> ^Node {
	p := x.parent
	w := p.right
	f := w.right
	/* @Verif
	assert w != t.sentinel && f != t.sentinel && (p.color == .Red && p.parent != t.sentinel ==> p.parent.color == .Black)
	assert exists top: int :: p.key < w.key && w.key < top && above(p, p.parent, t.sentinel, t.root, low, top, (blacks + 2 if p.color == .Black else blacks + 1)) && below(w.left, w, t.sentinel, p.key, w.key, blacks) && below(f, w, t.sentinel, w.key, top, blacks)
	*/
	w.color = p.color
	p.color = .Black
	f.color = .Black
	// @Verif assert exists top: int :: p.key < w.key && w.key < top && above(p, p.parent, t.sentinel, t.root, low, top, (blacks + 2 if w.color == .Black else blacks + 1)) && below(w.left, w, t.sentinel, p.key, w.key, blacks) && below(f, w, t.sentinel, w.key, top, blacks + 1)
	rotate_left(t, p)
	/* @Verif
	assert below(p.right, p, t.sentinel, p.key, w.key, blacks) && below(x, p, t.sentinel, low, p.key, blacks)
	assert exists top: int :: p.key < w.key && w.key < top && above(w, w.parent, t.sentinel, t.root, low, top, (blacks + 2 if w.color == .Black else blacks + 1)) && below(f, w, t.sentinel, w.key, top, blacks + 1)
	assert below(p, w, t.sentinel, low, w.key, blacks + 1)
	assert exists top: int :: p.key < w.key && w.key < top && above(w, w.parent, t.sentinel, t.root, low, top, (blacks + 2 if w.color == .Black else blacks + 1)) && below(w, w.parent, t.sentinel, low, top, (blacks + 2 if w.color == .Black else blacks + 1))
	assert t.root != t.sentinel
	assert exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n)
	assert exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n) && hangs(t.root, t.sentinel, t.sentinel, min(int), max(int), n) && above(t.root, t.sentinel, t.sentinel, t.root, min(int), max(int), n + 1)
	*/
	return t.root
}

// The farther child of the sibling is red: one rotation, and the missing black node is there.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.right && x.parent.left.color == .Black && x.parent.left.left.color == .Red
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result == t.root && result != nil && exists lo, hi: int, n: Zahl :: lo < hi && hangs(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n + 1)
*/
far_right :: proc(t: ^Tree, x: ^Node) -> ^Node {
	p := x.parent
	w := p.left
	f := w.left
	/* @Verif
	assert w != t.sentinel && f != t.sentinel && (p.color == .Red && p.parent != t.sentinel ==> p.parent.color == .Black)
	assert exists top: int :: w.key < p.key && top < w.key && above(p, p.parent, t.sentinel, t.root, top, high, (blacks + 2 if p.color == .Black else blacks + 1)) && below(w.right, w, t.sentinel, w.key, p.key, blacks) && below(f, w, t.sentinel, top, w.key, blacks)
	*/
	w.color = p.color
	p.color = .Black
	f.color = .Black
	// @Verif assert exists top: int :: w.key < p.key && top < w.key && above(p, p.parent, t.sentinel, t.root, top, high, (blacks + 2 if w.color == .Black else blacks + 1)) && below(w.right, w, t.sentinel, w.key, p.key, blacks) && below(f, w, t.sentinel, top, w.key, blacks + 1)
	rotate_right(t, p)
	/* @Verif
	assert below(p.left, p, t.sentinel, w.key, p.key, blacks) && below(x, p, t.sentinel, p.key, high, blacks)
	assert exists top: int :: w.key < p.key && top < w.key && above(w, w.parent, t.sentinel, t.root, top, high, (blacks + 2 if w.color == .Black else blacks + 1)) && below(f, w, t.sentinel, top, w.key, blacks + 1)
	assert below(p, w, t.sentinel, w.key, high, blacks + 1)
	assert exists top: int :: w.key < p.key && top < w.key && above(w, w.parent, t.sentinel, t.root, top, high, (blacks + 2 if w.color == .Black else blacks + 1)) && below(w, w.parent, t.sentinel, top, high, (blacks + 2 if w.color == .Black else blacks + 1))
	assert t.root != t.sentinel
	assert exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n)
	assert exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n) && hangs(t.root, t.sentinel, t.sentinel, min(int), max(int), n) && above(t.root, t.sentinel, t.sentinel, t.root, min(int), max(int), n + 1)
	*/
	return t.root
}

/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.left
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result != nil && exists lo, hi: int, n: Zahl :: lo < hi && hangs(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n + 1)
*/
repair_left :: proc(t: ^Tree, x: ^Node) -> ^Node {
	if x.parent.right.color == .Red do turn_left(t, x)
	w := x.parent.right
	if w.left.color == .Black && w.right.color == .Black do return red_sibling(t, x, w)
	if w.right.color == .Black do near_left(t, x)
	return far_left(t, x)
}

/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires x == x.parent.right
ensures t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
ensures result != nil && exists lo, hi: int, n: Zahl :: lo < hi && hangs(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n + 1)
*/
repair_right :: proc(t: ^Tree, x: ^Node) -> ^Node {
	if x.parent.left.color == .Red do turn_right(t, x)
	w := x.parent.left
	if w.left.color == .Black && w.right.color == .Black do return red_sibling(t, x, w)
	if w.left.color == .Black do near_right(t, x)
	return far_right(t, x)
}

// A black node is missing on every way that goes through x. It moves up until there is a red one that can get black, or until it is the root.
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil
requires exists low, high: int, blacks: Zahl :: low < high && hangs(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
ensures t.sentinel == old(t.sentinel)
ensures exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n)
*/
erase_fixup :: proc(t: ^Tree, x: ^Node) {
	x := x
	/* @Verif
	invariant x != nil && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
	invariant exists low, high: int, blacks: Zahl :: low < high && hangs(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
	*/
	for x != t.root && x.color == .Black {
		// @Verif assert x.parent != nil && exists low, high: int, blacks: Zahl :: low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
		if x == x.parent.left do x = repair_left(t, x)
		else do x = repair_right(t, x)
	}
	/* @Verif
	assert x == t.root && x != t.sentinel ==> x.parent == t.sentinel
	assert x != t.sentinel ==> exists low, high: int, n: Zahl :: low < x.key && x.key < high && below(x.left, x, t.sentinel, low, x.key, n) && below(x.right, x, t.sentinel, x.key, high, n) && above(x, x.parent, t.sentinel, t.root, low, high, n + 1)
	*/
	x.color = .Black
	/* @Verif
	assert x != t.sentinel ==> exists low, high: int, n: Zahl :: low < x.key && x.key < high && below(x.left, x, t.sentinel, low, x.key, n) && below(x.right, x, t.sentinel, x.key, high, n) && above(x, x.parent, t.sentinel, t.root, low, high, n + 1)
	assert x != t.sentinel ==> exists low, high: int, n: Zahl :: low < high && below(x, x.parent, t.sentinel, low, high, n) && above(x, x.parent, t.sentinel, t.root, low, high, n)
	*/
}

transplant :: proc(t: ^Tree, u, v: ^Node) {
	if u.parent == t.sentinel {
		t.root = v
	} else if u == u.parent.left {
		u.parent.left = v
	} else {
		u.parent.right = v
	}
	v.parent = u.parent
}

minimum :: proc(t: ^Tree, x: ^Node) -> ^Node {
	x := x
	for x.left != t.sentinel {
		x = x.left
	}
	return x
}

erase :: proc(t: ^Tree, key: int) {
	z := t.root
	for z != t.sentinel && z.key != key do z = z.left if key < z.key else z.right
	if z == t.sentinel do return

	y := z
	y_original_color := y.color
	x: ^Node = t.sentinel

	if z.left == t.sentinel {
		x = z.right
		transplant(t, z, z.right)
	} else if z.right == t.sentinel {
		x = z.left
		transplant(t, z, z.left)
	} else {
		y = minimum(t, z.right)
		y_original_color = y.color
		x = y.right
		if y.parent == z {
			x.parent = y
		} else {
			transplant(t, y, y.right)
			y.right = z.right
			y.right.parent = y
		}
		transplant(t, z, y)
		y.left = z.left
		y.left.parent = y
		y.color = z.color
	}

	if y_original_color == .Black {
		erase_fixup(t, x)
	}
	free(z)
}

// The same rules in Odin, to see that they are what one expects
blacks_below :: proc(x, up, end: ^Node, low, high: int) -> int {
	if x == end do return 0
	assert(x.parent == up && low < x.key && x.key < high)
	assert(x.color == .Black || x.left.color == .Black && x.right.color == .Black)
	left, right := blacks_below(x.left, x, end, low, x.key), blacks_below(x.right, x, end, x.key, high)
	assert(left == right)
	return left + (1 if x.color == .Black else 0)
}

main :: proc() {
	t: Tree
	t.sentinel = new(Node)
	t.sentinel.left, t.sentinel.right, t.sentinel.parent = t.sentinel, t.sentinel, t.sentinel
	t.root = t.sentinel
	check :: proc(t: Tree) -> int { return blacks_below(t.root, t.sentinel, t.sentinel, min(int), max(int)) }
	next :: proc(n: int) -> int { return (n * 7919 + 13) % 1009 }
	n := 1
	for _ in 0 ..< 1009 {
		n = next(n)
		insert(&t, n)
		assert(t.root.color == .Black)
		check(t)
	}
	assert(check(t) >= 4)
	for _ in 0 ..< 1009 {
		n = next(next(n))
		erase(&t, n)
		check(t)
	}
	for key in 0 ..< 1009 do erase(&t, key)
	assert(t.root == t.sentinel)
}
