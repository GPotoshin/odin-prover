package threads

Node :: struct {
	key: int,
	left:  ^Node `verif:"heap"`,
	right: ^Node `verif:"heap"`,
	left_thread, right_thread: bool,
}

/* @Verif
threaded :: pred(x, before, after: ^Node) {
	x != nil && (x.left == before if x.left_thread else threaded(x.left, before, x)) && (x.right == after if x.right_thread else threaded(x.right, x, after))
}
inside :: pred(x, y: ^Node) {
	x != nil && (x == y || !x.left_thread && inside(x.left, y) || !x.right_thread && inside(x.right, y))
}
one_wrong :: lemma(x, before, after, y: ^Node) {
	requires threaded(x, before, after) && inside(x, y)
	ensures y.right_thread ==> inside(x, y.right)
}
two_wrong :: lemma(x, before, after, y: ^Node) {
	requires threaded(x, before, after) && inside(x, y)
	ensures y.left_thread ==> y.left == before
}
three_wrong :: lemma(x, y: ^Node) {
	requires x != nil && y != nil
	ensures x.left == y
}
four_wrong :: lemma(x, y: ^Node) {
	requires inside(x, y)
	ensures inside(y, x)
}
five_wrong :: lemma(x, before, after: ^Node) {
	requires threaded(x, before, after)
	ensures false
}
*/

// Without the tree: a thread can lead anywhere.
// @Verif requires root != nil
walk_wrong :: proc(root: ^Node) -> ^Node {
	node := root
	for !node.left_thread { node = node.left }
	return node
}

// The flags are turned around.
// @Verif requires threaded(root, nil, nil)
other_flag_wrong :: proc(root: ^Node) -> int {
	node := root
	// @Verif invariant inside(root, node)
	for node.left_thread { node = node.left }
	return node.key
}

// A lemma is about one heap, and after a write there is another one.
// @Verif requires threaded(root, nil, nil) && inside(root, node)
// @Verif ensures threaded(root, nil, nil)
cut_wrong :: proc(root, node: ^Node) { node.left = nil }

main :: proc() {}

/* @Verif
ordered :: pred(x, before, after: ^Node, low, high: int) {
	x != nil && low < x.key && x.key < high &&
	(before == nil || before.key <= low) && (after == nil || high <= after.key) &&
	(x.left == before if x.left_thread else ordered(x.left, before, x, low, x.key)) &&
	(x.right == after if x.right_thread else ordered(x.right, x, after, x.key, high))
}
in_order :: pred(x, y: ^Node) {
	x != nil && (x == y || !x.left_thread && in_order(x.left, y) || !x.right_thread && in_order(x.right, y))
}
// A thread to the left goes to a smaller key, and a link too. But a thread to the right doesn't.
up_is_down_wrong :: lemma(x, y: ^Node, low, high: int) {
	requires ordered(x, nil, nil, low, high) && in_order(x, y)
	ensures y.right == nil || y.right.key < y.key
}
*/

// The keys get smaller here, and not larger.
// @Verif requires ordered(root, nil, nil, min(int), max(int))
first_wrong :: proc(root: ^Node) -> ^Node {
	p := root
	/* @Verif
	invariant in_order(root, p)
	decreases Zahl(max(int)) - p.key
	*/
	for !p.left_thread { p = p.left }
	return p
}
