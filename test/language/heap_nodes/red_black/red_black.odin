package red_black

// The red-black tree of https://x.com/v0xium/status/2138284793934839869: nodes with parents, and one sentinel where every branch ends.
// Proved is what its parts do: find() gives the right node, and a rotation keeps the search tree below it.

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
bst :: pred(x, end: ^Node, low, high: int) {
	x == end || x != nil && low < x.key && x.key < high && bst(x.left, end, low, x.key) && bst(x.right, end, x.key, high)
}
has :: pred(x, end: ^Node, key: int) { x != end && x != nil && (x.key == key || has(x.left, end, key) || has(x.right, end, key)) }

between :: lemma(x, end, n: ^Node, low, high: int) {
	requires bst(x, end, low, high) && visits(bst(x, end, low, high), n)
	ensures n != nil && low < n.key && n.key < high
}
bounds :: lemma(x, end: ^Node, key, low, high: int) {
	requires bst(x, end, low, high) && has(x, end, key)
	ensures low < key && key < high
}
*/

// @Verif requires bst(t.root, t.sentinel, min(int), max(int))
// @Verif ensures result == t.sentinel || result != nil && result.key == key
find :: proc(t: Tree, key: int) -> ^Node {
	x := t.root
	for x != t.sentinel && key != x.key {
		if key < x.key { x = x.left } else { x = x.right }
	}
	return x
}

// @Verif requires bst(x, end, low, high)
// @Verif ensures result == has(x, end, key)
is_there :: proc(x, end: ^Node, key: int, low, high: int) -> bool {
	if x == end { return false }
	if key == x.key { return true }
	if key < x.key { return is_there(x.left, end, key, low, x.key) }
	return is_there(x.right, end, key, x.key, high)
}

// @Verif requires t != nil && x != nil && x != t.sentinel && x.parent != nil && x.parent != x
// @Verif requires x.right != nil && x.right != t.sentinel && x.right != x && x.right != x.parent
// @Verif requires x.right.left != nil && x.right.left != x && x.right.left != x.right
// @Verif requires forall low, high: int :: bst(x, t.sentinel, low, high) ==> !visits(bst(x, t.sentinel, low, high), x.parent)
// @Verif ensures x.right == old(x.right.left) && old(x.right).parent == old(x.parent)
// @Verif ensures x.parent == old(x.right) && old(x.right).left == x
// @Verif ensures forall low, high: int :: old(bst(x, t.sentinel, low, high)) ==> bst(old(x.right), t.sentinel, low, high)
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
}

tree_init :: proc() -> Tree {
	t: Tree
	t.sentinel = new(Node)
	t.sentinel.left = t.sentinel
	t.sentinel.right = t.sentinel
	t.sentinel.parent = t.sentinel
	t.root = t.sentinel
	return t
}

insert :: proc(t: ^Tree, key: int) {
	z := new(Node)
	z.key, z.color = key, .Red
	z.left, z.right = t.sentinel, t.sentinel
	y, x := t.sentinel, t.root
	for x != t.sentinel {
		y = x
		if z.key < x.key { x = x.left } else { x = x.right }
	}
	z.parent = y
	if y == t.sentinel { t.root = z } else if z.key < y.key { y.left = z } else { y.right = z }
}

main :: proc() {
	t := tree_init()
	for key in ([?]int{20, 10, 40, 30, 50, 25}) do insert(&t, key)
	assert(find(t, 30).key == 30 && find(t, 31) == t.sentinel)
	assert(is_there(t.root, t.sentinel, 25, min(int), max(int)) && !is_there(t.root, t.sentinel, 26, min(int), max(int)))
	old_root := t.root
	rotate_left(&t, old_root)
	assert(t.root.key == 40 && t.root.left == old_root && old_root.right.key == 30 && old_root.parent == t.root)
	for key in ([?]int{10, 20, 25, 30, 40, 50}) do assert(find(t, key).key == key)
	assert(find(t, 0) == t.sentinel)
}
