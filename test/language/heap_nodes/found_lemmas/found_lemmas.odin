package found_lemmas

// What bst(x, low, high) says about x is true for each node that it looks at. Nobody has written that here: the lemma is guessed from the pred and proved.

Node :: struct {
	key:   int,
	left:  ^Node `verif:"heap"`,
	right: ^Node `verif:"heap"`,
}

/* @Verif
bst :: pred(x: ^Node, low, high: int) {
	x == nil || low < x.key && x.key < high && bst(x.left, low, x.key) && bst(x.right, x.key, high)
}
*/

// @Verif requires x != nil && x.right != nil && bst(x, low, high)
// @Verif ensures bst(result, low, high)
rotate_left :: proc(x: ^Node, low, high: int) -> ^Node {
	y := x.right
	x.right = y.left
	y.left = x
	return y
}

// @Verif requires bst(x, low, high) && n != nil && n.left == nil && n.right == nil && low < n.key && n.key < high
// @Verif requires !visits(bst(x, low, high), n)
// @Verif ensures bst(result, low, high)
// @Verif ensures forall m: ^Node :: m != nil && m != n && !old(visits(bst(x, low, high), m)) ==> m.right == old(m.right) && m.left == old(m.left)
// @Verif ensures forall m: ^Node :: m.key == old(m.key)
insert :: proc(x, n: ^Node, low, high: int) -> ^Node {
	if x == nil do return n
	if n.key < x.key do x.left = insert(x.left, n, low, x.key)
	else if n.key > x.key do x.right = insert(x.right, n, x.key, high)
	return x
}

main :: proc() {
	nodes := [3]Node{{key = 2}, {key = 1}, {key = 3}}
	root: ^Node
	for &node in nodes do root = insert(root, &node, 0, 10)
	assert(root.key == 2 && root.left.key == 1 && root.right.key == 3)
	root = rotate_left(root, 0, 10)
	assert(root.key == 3 && root.left.key == 2 && root.left.left.key == 1)
}
