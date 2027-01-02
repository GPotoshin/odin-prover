package trees

// A change that makes a circle, or that hangs in something unknown

Node :: struct {
	key: int,
	is_red: bool,
	left:   ^Node `verif:"heap"`,
	right:  ^Node `verif:"heap"`,
	parent: ^Node `verif:"heap"`,
}

/* @Verif
is_tree :: pred(x: ^Node) { x == nil || is_tree(x.left) && is_tree(x.right) }
on_left :: pred(x, y: ^Node) { x != nil && (x == y || on_left(x.left, y)) }
*/

// @Verif requires x != nil && is_tree(x)
// @Verif ensures is_tree(result)
left :: proc(x: ^Node) -> ^Node { return x.left }

// @Verif requires x != nil && is_tree(x)
// @Verif ensures is_tree(x)
link_wrong :: proc(x, y: ^Node) { x.left = y }

// @Verif requires x != nil && is_tree(x)
// @Verif ensures is_tree(x.left)
circle_wrong :: proc(x: ^Node) { x.left = x }

// @Verif requires x != nil && is_tree(x)
// @Verif ensures false
nothing_wrong :: proc(x: ^Node) { }

// @Verif requires x != nil
// @Verif ensures is_tree(x)
any_wrong :: proc(x: ^Node) { }

main :: proc() {
	a := Node{key = 1}
	circle_wrong(&a)
	assert(a.left == &a)
}
