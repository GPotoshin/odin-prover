package red_black

Node :: struct {
	key:    int,
	left:   ^Node `verif:"heap"`,
	right:  ^Node `verif:"heap"`,
	parent: ^Node `verif:"heap"`,
}

Tree :: struct { root, sentinel: ^Node }

/* @Verif
bst :: pred(x, end: ^Node, low, high: int) {
	x == end || x != nil && low < x.key && x.key < high && bst(x.left, end, low, x.key) && bst(x.right, end, x.key, high)
}
way :: pred(x: ^Node, n: int) { n <= 0 || x != nil && way(x.right, n - 1) }

// With fewer steps to go it can lead back, so there is no least number of steps that gets smaller.
no_circle_wrong :: lemma(x: ^Node, n: int) {
	requires way(x, n) && n > 3
	ensures x.right != x
}
*/

// Nothing says that it is a tree.
// @Verif requires t.root != nil
// @Verif ensures result == t.sentinel || result.key == key
find_wrong :: proc(t: Tree, key: int) -> ^Node {
	x := t.root
	for x != t.sentinel && key != x.key {
		if key < x.key { x = x.left } else { x = x.right }
	}
	return x
}

// It goes to the wrong side, so it doesn't find everything.
// @Verif requires bst(t.root, t.sentinel, min(int), max(int)) && t.root != t.sentinel && t.root.key == key
// @Verif ensures result == t.sentinel
other_side_wrong :: proc(t: Tree, key: int) -> ^Node {
	x := t.root
	for x != t.sentinel && key != x.key {
		if key > x.key { x = x.left } else { x = x.right }
	}
	return x
}

// It never ends if x.right is x, and way(x, n) is true for that.
// @Verif requires way(x, n)
// @Verif decreases way(at, n)
around_wrong :: proc(x: ^Node, n: int) {
	at := x
	for at != nil { at = at.right }
}

// The parent can be a part of what it turns.
// @Verif requires t != nil && x != nil && x != t.sentinel && x.parent != nil && x.parent != x
// @Verif requires x.right != nil && x.right != t.sentinel && x.right != x && x.right != x.parent
// @Verif requires x.right.left != nil && x.right.left != x && x.right.left != x.right
// @Verif ensures forall low, high: int :: old(bst(x, t.sentinel, low, high)) ==> bst(old(x.right), t.sentinel, low, high)
rotate_left_wrong :: proc(t: ^Tree, x: ^Node) {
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
}

main :: proc() {
	sentinel, a, b: Node
	a = {key = 1, left = &sentinel, right = &b}
	t := Tree{&a, &sentinel}
	assert(other_side_wrong(t, 1) == &a)
}
