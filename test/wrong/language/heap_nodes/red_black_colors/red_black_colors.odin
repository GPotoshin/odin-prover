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

inside :: lemma(x, up, end, n: ^Node, low, high: int, blacks: Zahl) {
	requires below(x, up, end, low, high, blacks) && visits(below(x, up, end, low, high, blacks), n) && end != nil
	ensures n == end || n != nil && low < n.key && n.key < high
}
outside :: lemma(z, up, end, root, n: ^Node, low, high: int, blacks: Zahl) {
	requires above(z, up, end, root, low, high, blacks) && visits(above(z, up, end, root, low, high, blacks), n) && low < high && end != nil
	ensures n == end || n != nil && (n.key <= low || n.key >= high)
}
closed :: lemma(z, up, end, root: ^Node, low, high: int, blacks: Zahl) {
	requires above(z, up, end, root, low, high, blacks) && below(z, up, end, low, high, blacks) && low < high && end != nil && end.color == .Black
	requires z.color == .Red && up != end ==> up.color == .Black
	ensures exists n: Zahl :: below(root, end, end, min(int), max(int), n)
}

// One black node is missing below z
one_missing_wrong :: lemma(z, up, end, root: ^Node, low, high: int, blacks: Zahl) {
	requires above(z, up, end, root, low, high, blacks + 1) && below(z, up, end, low, high, blacks) && low < high && end != nil && end.color == .Black && z.color == .Black
	ensures exists n: Zahl :: below(root, end, end, min(int), max(int), n)
}
// Two red nodes one above the other
closed_wrong :: lemma(z, up, end, root: ^Node, low, high: int, blacks: Zahl) {
	requires above(z, up, end, root, low, high, blacks) && below(z, up, end, low, high, blacks) && low < high && end != nil && end.color == .Black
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
ensures forall lo, hi: int, n: Zahl :: old(above(x, x.parent, t.sentinel, t.root, lo, hi, n)) && // the place stays
	lo < x.key && x.key < hi && lo < old(x.right).key && old(x.right).key < hi && (x.right == t.sentinel || lo < x.right.key && x.right.key < hi) ==>
	above(old(x.right), old(x.parent), t.sentinel, t.root, lo, hi, n)
ensures forall n: Zahl :: old(below(x.right.left, x.right, t.sentinel, x.key, x.right.key, n)) && // and so does what changes its parent
	(old(x.parent) == t.sentinel || old(x.parent).key <= x.key || old(x.parent).key >= old(x.right).key) ==> below(x.right, x, t.sentinel, x.key, old(x.right).key, n)
ensures forall k: int, n: Zahl :: old(below(x.left, x, t.sentinel, k, x.key, n)) && // and what it keeps
	old(x.right).key > x.key && (x.right == t.sentinel || x.right.key > x.key) && (old(x.parent) == t.sentinel || old(x.parent).key <= k || old(x.parent).key >= x.key) ==> below(x.left, x, t.sentinel, k, x.key, n)
*/
rotate_left_wrong :: proc(t: ^Tree, x: ^Node) {
	y := x.right
	x.right = y.left
	if y.left != t.sentinel {
		// y.left.parent = x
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
}

// @Verif witness low, high: int
// @Verif witness blacks: Zahl

// The grandparent stays black
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red && z.parent.color == .Red
requires low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
requires y.color == .Red && (z.parent == z.parent.parent.left && y == z.parent.parent.right || z.parent == z.parent.parent.right && y == z.parent.parent.left)
ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)
ensures result != nil && result != t.sentinel && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
*/
still_black_wrong :: proc(t: ^Tree, z, y: ^Node) -> ^Node {
	p := z.parent
	p.color = .Black
	y.color = .Black
	return z.parent.parent
}

// The uncle stays red
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red && z.parent.color == .Red
requires low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
requires y.color == .Red && (z.parent == z.parent.parent.left && y == z.parent.parent.right || z.parent == z.parent.parent.right && y == z.parent.parent.left)
ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)
ensures result != nil && result != t.sentinel && result.color == .Red && t.sentinel == old(t.sentinel) && t.sentinel.color == .Black
*/
red_uncle_wrong :: proc(t: ^Tree, z, y: ^Node) -> ^Node {
	p, g := z.parent, z.parent.parent
	p.color = .Black
	g.color = .Red
	return g
}

// The root can be red in the end
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && z != nil && z != t.sentinel && z.color == .Red
requires exists low, high: int, blacks: Zahl :: low < high && below(z, z.parent, t.sentinel, low, high, blacks) && above(z, z.parent, t.sentinel, t.root, low, high, blacks)
ensures exists n: Zahl :: below(t.root, t.sentinel, t.sentinel, min(int), max(int), n)
*/
without_fixup_wrong :: proc(t: ^Tree, z: ^Node) { t.root.color = .Black }

// The sibling stays black
/* @Verif
requires t != nil && t.sentinel != nil && t.sentinel.color == .Black && x != nil && x != t.root && x.color == .Black
requires low < high && below(x, x.parent, t.sentinel, low, high, blacks) && above(x, x.parent, t.sentinel, t.root, low, high, blacks + 1)
requires w != nil && w.color == .Black && w.left.color == .Black && w.right.color == .Black && x == x.parent.left && w == x.parent.right && x.parent.color == .Black
ensures result != nil && exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n + 1)
*/
black_sibling_wrong :: proc(t: ^Tree, x, w: ^Node) -> ^Node { return x.parent }
