package changed_trees

Node :: struct {
	key:   int,
	flag:  bool,
	left:  ^Node `verif:"heap"`,
	right: ^Node `verif:"heap"`,
}

/* @Verif
bst :: pred(x: ^Node, low, high: int) {
	x == nil || low < x.key && x.key < high && bst(x.left, low, x.key) && bst(x.right, x.key, high)
}
is_tree :: pred(x: ^Node) { x == nil || is_tree(x.left) && is_tree(x.right) }
list :: pred(x: ^Node) { x == nil || list(x.right) }
until_flag :: pred(x: ^Node) { x == nil || x.flag || until_flag(x.right) }
late :: pred(x: ^Node) { x == nil || late(x.right) && x.key > 0 }
some :: pred(x: ^Node, k: int) { x != nil && (x.key == k || some(x.left, k) || some(x.right, k)) }
steps :: pred(x: ^Node, k: int) { k == 0 || x != nil && steps(x.right, k - 1) }

only_the_root_wrong :: lemma(x, n: ^Node, low, high: int) {
	requires bst(x, low, high) && visits(bst(x, low, high), n)
	ensures n == x
}
never_wrong :: lemma(x, n: ^Node) {
	requires visits(list(x), n)
	ensures false
}
left_too_wrong :: lemma(x: ^Node) {
	requires x != nil && x.left != nil && list(x)
	ensures visits(list(x), x.left)
}
all_wrong :: lemma(x, n: ^Node) {
	requires list(x)
	ensures visits(list(x), n)
}
no_tree_wrong :: lemma(x: ^Node, low, high: int) {
	requires bst(x, low, high)
	ensures x == nil
}
// With a second way to go on it can lead back.
no_circle_wrong :: lemma(x: ^Node, k: int) {
	requires x != nil && steps(x, k) && k > 1
	ensures x.right != x
}
not_all_true_wrong :: lemma(x, n: ^Node, k: int) {
	requires some(x, k) && visits(some(x, k), n)
	ensures some(n, k)
}
*/

// Both sides can lead to the same node here, and then the rotation makes a circle.
// @Verif requires x != nil && x.right != nil && is_tree(x)
// @Verif ensures is_tree(result)
rotate_wrong :: proc(x: ^Node) -> ^Node {
	y := x.right
	x.right = y.left
	y.left = x
	return y
}

// @Verif requires x != nil && x.right != nil && bst(x, 0, 100)
// @Verif ensures bst(result, 0, 100)
twisted_wrong :: proc(x: ^Node) -> ^Node {
	y := x.right
	x.right = y.right
	y.left = x
	return y
}

// The new one can be a node of the tree.
// @Verif requires bst(x, low, high) && n != nil && low < n.key && n.key < high
// @Verif ensures bst(result, low, high)
insert_wrong :: proc(x, n: ^Node, low, high: int) -> ^Node {
	if x == nil { return n }
	if n.key < x.key { x.left = insert_wrong(x.left, n, low, x.key) }
	else if n.key > x.key { x.right = insert_wrong(x.right, n, x.key, high) }
	return x
}

// @Verif requires list(x) && n != nil
// @Verif ensures list(result)
push_wrong :: proc(x, n: ^Node) -> ^Node { n.right = x; return n }

// @Verif requires list(x) && list(y)
// @Verif ensures list(result)
reverse_onto_wrong :: proc(x, y: ^Node) -> ^Node {
	done, rest := y, x
	// @Verif invariant list(done) && list(rest)
	for rest != nil {
		next := rest.right
		rest.right = done
		done = rest
		rest = next
	}
	return done
}

// @Verif requires bst(x, 0, 100) && n != nil
// @Verif ensures bst(x, 0, 100)
some_node_wrong :: proc(x, n: ^Node) { n.left = nil; n.key = 7 }

// @Verif requires list(x) && n != nil
// @Verif ensures list(x)
circle_wrong :: proc(x, n: ^Node) { n.right = x }

// @Verif requires until_flag(x) && n != nil
// @Verif ensures until_flag(x)
unset_wrong :: proc(x, n: ^Node) { n.flag = false }

// @Verif requires late(x) && n != nil
// @Verif ensures late(x)
late_wrong :: proc(x, n: ^Node) { n.key = 0 }

// @Verif requires some(x, k) && n != nil
// @Verif ensures some(x, k)
some_wrong :: proc(x, n: ^Node, k: int) { n.key = k + 1 }

// @Verif requires !some(x, k) && n != nil
// @Verif ensures !some(x, k)
none_wrong :: proc(x, n: ^Node, k: int) { n.key = k }

// @Verif requires bst(x, 0, 100) && x != nil && x.right != nil
// @Verif ensures false
nothing_wrong :: proc(x: ^Node) { y := x.right; x.right = y.left; y.left = x }

// @Verif requires list(x) && x != nil
// @Verif ensures !list(x)
opposite_wrong :: proc(x: ^Node) { x.key = 3 }

// It walks in a circle for ever.
// @Verif requires n != nil
walk_wrong :: proc(n: ^Node) {
	// @Verif decreases list(at)
	for at := n; at != nil; at = at.right {}
}

main :: proc() {
	a, b: Node
	a.right, b.key = &b, 1
	top := rotate_wrong(&a)
	assert(top == &b && b.left == &a && a.right == nil)
	circle_wrong(&a, &a)
	assert(a.right == &a)
	assert(push_wrong(&b, &b).right == &b)
	late_wrong(&b, &b)
	assert(b.key == 0)
	c, d: Node
	c.right, d.key = &d, 9
	assert(reverse_onto_wrong(&c, nil) == &d)
	none_wrong(&c, &c, 4)
	some_wrong(&d, &d, 9)
	assert(c.key == 4 && d.key == 10)
}
