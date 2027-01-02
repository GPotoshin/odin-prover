package threads

/*
A search tree without a stack and without recursion: an empty link is a thread to the neighbour in order, and two flags say which links are
threads. That is from https://x.com/v0xium/status/2138284793934839869, see playground/threaded.

A lemma about nodes is proved for every heap, and the proof of the code finds it by itself.
*/
Node :: struct {
	key: int,
	left:  ^Node `verif:"heap"`,
	right: ^Node `verif:"heap"`,
	left_thread, right_thread: bool,
}

/* @Verif
// Everything in x lies between the nodes 'before' and 'after', and these are nil at the two ends.
threaded :: pred(x, before, after: ^Node, low, high: int) {
	x != nil && low < x.key && x.key < high &&
	(before == nil || before.key <= low) && (after == nil || high <= after.key) &&
	(x.left == before if x.left_thread else threaded(x.left, before, x, low, x.key)) &&
	(x.right == after if x.right_thread else threaded(x.right, x, after, x.key, high))
}

// From x one gets down to y without a thread.
inside :: pred(x, y: ^Node) {
	x != nil && (x == y || !x.left_thread && inside(x.left, y) || !x.right_thread && inside(x.right, y))
}

// And what is under y is a threaded tree as well.
part :: lemma(x, before, after, y: ^Node, low, high: int) {
	requires threaded(x, before, after, low, high) && inside(x, y)
	ensures exists first, last: ^Node, from, to: int :: threaded(y, first, last, from, to)
}

// So every step from a node in the tree leads to another one in there, or out of it at one of the ends.
neighbours :: lemma(x, before, after, y: ^Node, low, high: int) {
	requires threaded(x, before, after, low, high) && inside(x, y)
	ensures y != nil && low < y.key && y.key < high
	ensures y.left == before && y.left_thread || inside(x, y.left) && y.left.key < y.key
	ensures y.right == after && y.right_thread || inside(x, y.right) && y.key < y.right.key
}
*/

// @Verif requires root == nil || threaded(root, nil, nil, min(int), max(int))
inorder :: proc(root: ^Node) -> (sum: int) {
	if root == nil { return }
	node := root
	/* @Verif
	invariant inside(root, node)
	decreases Zahl(node.key) - min(int)
	*/
	for !node.left_thread { node = node.left }
	/* @Verif
	invariant inside(root, node)
	decreases Zahl(max(int)) - node.key
	*/
	for {
		sum = 10 * sum + node.key
		if node.right_thread {
			node = node.right
			if node == nil { break }
		} else {
			// @Verif ghost last := node
			node = node.right
			/* @Verif
			invariant inside(root, node) && exists next: ^Node, high: int :: threaded(node, last, next, last.key, high)
			decreases Zahl(node.key) - min(int)
			*/
			for !node.left_thread { node = node.left }
		}
	}
	return
}

// @Verif requires threaded(root, nil, nil, min(int), max(int)) && inside(root, node)
parent :: proc(node, root: ^Node) -> ^Node {
	if node == root { return nil }
	x, y := node, node
	/* @Verif
	invariant inside(root, x) && inside(root, y)
	decreases Zahl(max(int)) - y.key
	*/
	for {
		if y.right_thread {
			p := y.right
			if p == nil || p.left != node {
				p = x
				/* @Verif
				invariant inside(root, p)
				decreases Zahl(p.key) - min(int)
				*/
				for !p.left_thread { p = p.left }
				p = p.left
			}
			return p
		} else if x.left_thread {
			p := x.left
			if p == nil || p.right != node {
				p = y
				/* @Verif
				invariant inside(root, p)
				decreases Zahl(max(int)) - p.key
				*/
				for !p.right_thread { p = p.right }
				p = p.right
			}
			return p
		}
		x = x.left
		y = y.right
	}
}

main :: proc() {
	a, c, e := Node{key = 1, left_thread = true, right_thread = true}, Node{key = 3, left_thread = true, right_thread = true}, Node{key = 5, left_thread = true, right_thread = true}
	b := Node{key = 2, left = &a, right = &c}
	d := Node{key = 4, left = &b, right = &e}
	a.right, c.left, c.right, e.left = &b, &b, &d, &d
	assert(inorder(&d) == 12345 && inorder(nil) == 0)
	assert(parent(&a, &d) == &b && parent(&c, &d) == &b && parent(&b, &d) == &d && parent(&e, &d) == &d && parent(&d, &d) == nil)
}
