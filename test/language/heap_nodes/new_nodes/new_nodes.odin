package new_nodes

// new(Node) is a node that nobody had before.

Node :: struct {
	key:    int,
	is_red: bool,
	left:   ^Node `verif:"heap"`,
	right:  ^Node `verif:"heap"`,
	parent: ^Node `verif:"heap"`,
}

Tree :: struct { root, sentinel: ^Node }

// @Verif ensures result.root == result.sentinel && result.root != nil
// @Verif ensures result.root.left == result.root && !result.root.is_red
tree_init :: proc() -> Tree {
	t: Tree
	t.sentinel = new(Node)
	t.sentinel.is_red = false
	t.sentinel.left = t.sentinel
	t.sentinel.right = t.sentinel
	t.sentinel.parent = t.sentinel
	t.root = t.sentinel
	return t
}

// @Verif ensures result
differ :: proc() -> bool { a := new(Node); b := new(Node); return a != b && a != nil }

// @Verif ensures result == 1
keeps :: proc() -> int { a := new(Node); a.key = 1; b := new_clone(Node{key = 2, left = a}); return b.left.key }

// @Verif requires x != nil
// @Verif ensures result
other :: proc(x: ^Node) -> bool { a := new(Node); return a != x && a != x.left && (x.left == nil || a != x.left.right) }

// @Verif requires x != nil
// @Verif ensures x.key == old(x.key) && x.left == old(x.left)
unchanged :: proc(x: ^Node) { a := new(Node); a.key = 7; a.left = a }

// @Verif requires x != nil
// @Verif modifies x.left
// @Verif ensures x.left != nil && x.left.key == key && x.left != x && x.left != old(x.left)
// @Verif ensures x.key == old(x.key)
add :: proc(x: ^Node, key: int) { x.left = new_clone(Node{key = key}) }

// @Verif requires x != nil && y != nil && x != y
// @Verif ensures y.left == old(y.left) && y.key == old(y.key) && x.left.key == 3
calls :: proc(x, y: ^Node) { add(x, 3) }

// @Verif requires n >= 0
// @Verif ensures result == nil || result.key < n
list :: proc(n: int) -> ^Node {
	first: ^Node
	for i in 0..<n do first = new_clone(Node{key = i, left = first})
	return first
}

// @Verif requires n >= 0 && x != nil
// @Verif modifies x.left
// @Verif ensures x.key == old(x.key)
loop :: proc(x: ^Node, n: int) { for i in 0..<n do x.left = new_clone(Node{key = i, left = x.left}) }

/* @Verif
is_tree :: pred(x: ^Node) { x == nil || is_tree(x.left) && is_tree(x.right) }
*/

// @Verif requires is_tree(l) && is_tree(r)
// @Verif ensures is_tree(result)
join :: proc(l, r: ^Node) -> ^Node { return new_clone(Node{left = l, right = r}) }

// @Verif ensures is_tree(result)
leaf :: proc() -> ^Node { return new(Node) }

// @Verif requires t != nil && t.root != nil
// @Verif ensures t.root == old(t.root) && t.root.left != nil
in_tree :: proc(t: ^Tree) { z := new(Node); z.key = 5; if t.root.left == nil do t.root.left = z }

// @Verif ensures result == (1 if c else 2)
either :: proc(c: bool) -> int { a := new(Node); b := a; if c { b = new(Node); b.key = 1 } else { b.key = 2 }; return b.key }

// @Verif requires is_tree(l) && is_tree(r)
// @Verif ensures is_tree(result)
join2 :: proc(l, r: ^Node, key: int) -> ^Node { n := new(Node); n.key = key; n.left = l; n.right = r; return n }

// @Verif requires n >= 0
// @Verif ensures is_tree(result)
chain :: proc(n: int) -> ^Node { first: ^Node; for i in 0..<n do first = new_clone(Node{key = i, left = first}); return first }

main :: proc() {
	t := tree_init()
	assert(t.root.left == t.root && differ() && keeps() == 1)
	x := Node{key = 1}
	add(&x, 3)
	assert(x.left.key == 3 && other(&x) && list(3).key == 2 && either(true) == 1 && join2(nil, nil, 4).key == 4)
}
