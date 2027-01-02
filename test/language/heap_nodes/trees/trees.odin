package trees

// is_tree is the smallest set that its body allows, so a circle isn't in it, and going down in a tree comes to an end.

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
paint :: proc(x: ^Node) { x.is_red = true }

// @Verif requires x != nil && is_tree(x)
// @Verif ensures is_tree(x)
cut :: proc(x: ^Node) { x.left = nil; x.right = nil }

// @Verif requires x != nil && is_tree(x)
// @Verif ensures result == nil || result.key == key
find :: proc(x: ^Node, key: int) -> ^Node {
	x := x
	for x != nil {
		if key == x.key do return x
		if key < x.key do x = x.left
		else do x = x.right
	}
	return nil
}

// @Verif requires x != nil && is_tree(x)
// @Verif ensures result != nil && result.left == nil
smallest :: proc(x: ^Node) -> ^Node {
	x := x
	for x.left != nil do x = x.left
	return x
}

// @Verif requires x != nil && x.left == x
// @Verif ensures !is_tree(x)
circle :: proc(x: ^Node) { }

main :: proc() {
	a := Node{key = 1}
	b := Node{key = 2, left = &a}
	assert(find(&b, 1) == &a && find(&b, 3) == nil && smallest(&b) == &a && left(&b) == &a)
	cut(&b)
	assert(b.left == nil)
}
