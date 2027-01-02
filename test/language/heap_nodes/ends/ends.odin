package ends

// The same with a node that stands for nil. Nobody says what gets smaller: a pointer that is in the recursive set does.

Node :: struct {
	key: int,
	marked: bool,
	left:   ^Node `verif:"heap"`,
	right:  ^Node `verif:"heap"`,
	parent: ^Node `verif:"heap"`,
}

Tree :: struct { root, sentinel: ^Node }

/* @Verif
is_tree :: pred(x: ^Node) { x == nil || is_tree(x.left) && is_tree(x.right) }
is_below :: pred(t: ^Tree, x: ^Node) { x == t.sentinel || x != nil && is_below(t, x.left) && is_below(t, x.right) }
*/

// @Verif requires t != nil && is_below(t, t.root)
// @Verif ensures result == t.sentinel || result.key == key
find :: proc(t: ^Tree, key: int) -> ^Node {
	x := t.root
	for x != t.sentinel {
		if key == x.key {
			return x
		} else if key < x.key {
			x = x.left
		} else {
			x = x.right
		}
	}
	return t.sentinel
}

// @Verif requires x != nil && is_tree(x)
// @Verif ensures result != nil
last :: proc(x: ^Node) -> ^Node { return x if x.right == nil else last(x.right) }

// @Verif requires is_tree(x)
// @Verif ensures is_tree(x)
mark :: proc(x: ^Node) { x := x; for x != nil { x.marked = true; x = x.left } }

// @Verif requires is_tree(x)
mark_all :: proc(x: ^Node) { if x == nil do return; x.marked = true; mark_all(x.left); mark_all(x.right) }
