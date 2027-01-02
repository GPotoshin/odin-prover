package changed_trees

// Nodes that change, and any pointer can lead to any of them. visits(bst(x, low, high), n) says that bst(x, low, high) looks at the node n.
// A write to a node that it doesn't look at changes nothing about it.

Node :: struct {
	key:   int,
	flag:  bool,
	left:  ^Node `verif:"heap"`,
	right: ^Node `verif:"heap"`,
}

/* @Verif
list :: pred(x: ^Node) { x == nil || list(x.right) }
until_flag :: pred(x: ^Node) { x == nil || x.flag || until_flag(x.right) }
bst :: pred(x: ^Node, low, high: int) {
	x == nil || low < x.key && x.key < high && bst(x.left, low, x.key) && bst(x.right, x.key, high)
}

between :: lemma(x, n: ^Node, low, high: int) {
	requires bst(x, low, high) && visits(bst(x, low, high), n)
	ensures n != nil && low < n.key && n.key < high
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

// @Verif requires x != nil && x.left != nil && bst(x, low, high)
// @Verif ensures bst(result, low, high)
rotate_right :: proc(x: ^Node, low, high: int) -> ^Node {
	y := x.left
	x.left = y.right
	y.right = x
	return y
}

// @Verif requires bst(x, low, high) && n != nil && n.left == nil && n.right == nil && low < n.key && n.key < high
// @Verif requires !visits(bst(x, low, high), n)
// @Verif ensures bst(result, low, high)
// @Verif ensures forall m: ^Node :: m != nil && m != n && !old(visits(bst(x, low, high), m)) ==> m.right == old(m.right) && m.left == old(m.left)
// @Verif ensures forall m: ^Node :: m.key == old(m.key)
insert :: proc(x, n: ^Node, low, high: int) -> ^Node {
	if x == nil { return n }
	if n.key < x.key { x.left = insert(x.left, n, low, x.key) }
	else if n.key > x.key { x.right = insert(x.right, n, x.key, high) }
	return x
}

// @Verif requires list(x) && n != nil && n.right == nil && !visits(list(x), n)
// @Verif ensures list(result)
// @Verif ensures forall m: ^Node :: visits(list(result), m) ==> m == n || old(visits(list(x), m))
// @Verif ensures forall m: ^Node :: m != nil && m != n && !old(visits(list(x), m)) ==> m.right == old(m.right)
append_to :: proc(x, n: ^Node) -> ^Node {
	if x == nil { return n }
	x.right = append_to(x.right, n)
	return x
}

// @Verif requires list(x)
// @Verif ensures list(result)
reverse :: proc(x: ^Node) -> ^Node {
	done: ^Node
	rest := x
	// @Verif invariant list(done) && list(rest)
	// @Verif invariant forall n: ^Node :: !(visits(list(done), n) && visits(list(rest), n))
	for rest != nil {
		next := rest.right
		rest.right = done
		done = rest
		rest = next
	}
	return done
}

// @Verif requires n != nil && list(x) && !visits(list(x), n)
// @Verif ensures list(result) && result == n
push :: proc(x, n: ^Node) -> ^Node { n.right = x; return n }

// @Verif requires list(x) && n != nil && !visits(list(x), n)
// @Verif ensures list(x)
elsewhere :: proc(x, n: ^Node) { n.right = n }

// It doesn't look behind the first flag.
// @Verif requires x != nil && x.flag && n != nil && n != x
// @Verif ensures until_flag(x)
behind_the_flag :: proc(x, n: ^Node) { n.flag = false; n.right = x }

// @Verif requires list(x) && n != nil
// @Verif ensures list(x)
another_field :: proc(x, n: ^Node) { n.key = 5; n.left = x }

length :: proc(x: ^Node) -> (n: int) { for at := x; at != nil; at = at.right do n += 1; return }

main :: proc() {
	nodes: [6]Node
	for &node, i in nodes do node.key = 10 * (i + 1)
	root := insert(nil, &nodes[2], 0, 100)
	for i in ([?]int{0, 4, 1, 3, 5}) do root = insert(root, &nodes[i], 0, 100)
	assert(root == &nodes[2] && root.left == &nodes[0] && root.left.right == &nodes[1])
	root = rotate_left(root, 0, 100)
	assert(root.key == 50 && root.left.key == 30 && root.left.right.key == 40)
	root = rotate_right(root, 0, 100)
	assert(root.key == 30 && root.right.left.key == 40)

	a, b, c, d: Node
	a.key, b.key, c.key = 1, 2, 3
	all := append_to(append_to(append_to(nil, &a), &b), &c)
	assert(all == &a && length(all) == 3)
	all = reverse(all)
	assert(all == &c && all.right == &b && length(all) == 3)
	all = push(all, &d)
	assert(all == &d && length(all) == 4)
	another_field(all, &b)
	assert(length(all) == 4)
	alone: Node
	elsewhere(all, &alone)
	assert(length(all) == 4 && alone.right == &alone)
	d.flag = true
	behind_the_flag(all, &a)
	assert(a.right == all)
}
