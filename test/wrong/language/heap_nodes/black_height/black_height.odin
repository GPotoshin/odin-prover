package black_height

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

// Not every way has as many black nodes as the whole tree
all_as_high_wrong :: lemma(x, up, end: ^Node, low, high: int, blacks: Zahl) {
	requires below(x, up, end, low, high, blacks) && x != end && end != nil
	ensures below(x.left, x, end, low, x.key, blacks)
}
// An end can hang under anything, so its key says nothing
inside_wrong :: lemma(x, up, end, n: ^Node, low, high: int, blacks: Zahl) {
	requires below(x, up, end, low, high, blacks) && visits(below(x, up, end, low, high, blacks), n) && end != nil
	ensures low < n.key && n.key < high
}
*/
