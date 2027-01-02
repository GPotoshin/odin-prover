package new_nodes

// It isn't where it was before, and it isn't alone any more once somebody else has it.

Node :: struct {
	key:    int,
	is_red: bool,
	left:   ^Node `verif:"heap"`,
	right:  ^Node `verif:"heap"`,
	parent: ^Node `verif:"heap"`,
}

// @Verif ensures false
nothing_wrong :: proc() { a := new(Node); b := new(Node); a.key = 1; b.key = 2 }

// @Verif ensures result
same_wrong :: proc() -> bool { a := new(Node); b := new(Node); return a == b }

// @Verif requires x != nil
// @Verif ensures x.left == old(x.left)
link_wrong :: proc(x: ^Node) { a := new(Node); x.left = a }

// @Verif requires x != nil
// @Verif modifies x.left
// @Verif ensures x.left != nil && x.left.key == key && x.left != x && x.left != old(x.left)
// @Verif ensures x.key == old(x.key)
add :: proc(x: ^Node, key: int) { x.left = new_clone(Node{key = key}) }

// @Verif requires x != nil && y != nil
// @Verif ensures y.left == old(y.left)
calls_wrong :: proc(x, y: ^Node) { add(x, 3) }

// @Verif requires x != nil
// @Verif ensures false
twice_wrong :: proc(x: ^Node) { add(x, 3); y := x.left; add(x, 4); add(y, 5) }

// @Verif requires x != nil
// @Verif modifies x.left
too_much_wrong :: proc(x: ^Node, key: int) { x.left = new_clone(Node{key = key}); x.key = 3 }

// @Verif requires n >= 0
// @Verif ensures false
list_wrong :: proc(n: int) { first: ^Node; for i in 0..<n do first = new_clone(Node{key = i, left = first}); last := new(Node) }

// @Verif requires n >= 0 && x != nil
// @Verif ensures x.key == old(x.key)
loop_wrong :: proc(x: ^Node, n: int) { p := x; for i in 0..<n { p.key = i; p = new(Node) } }

/* @Verif
is_tree :: pred(x: ^Node) { x == nil || is_tree(x.left) && is_tree(x.right) }
*/

// @Verif requires a != nil
// @Verif ensures result
freed_wrong :: proc(a: ^Node) -> bool { free(a); return a.key == a.key }

// @Verif ensures result
freed2_wrong :: proc() -> bool { a := new(Node); free(a); b := new(Node); return a != b }

// @Verif ensures result == 0
mixed_wrong :: proc(c: bool) -> int { a := new(Node); b := new(Node) if c else a; b.key = 3; return a.key }

// @Verif requires is_tree(l) && is_tree(r)
// @Verif ensures is_tree(result)
join_wrong :: proc(l, r: ^Node) -> ^Node { n := new(Node); n.left = n; n.right = r; return n }

// @Verif requires is_tree(l) && l != nil
// @Verif ensures is_tree(l)
back_wrong :: proc(l: ^Node) { n := new(Node); l.left = n; n.left = l }

// @Verif requires is_tree(l) && l != nil
// @Verif ensures is_tree(l)
back2_wrong :: proc(l: ^Node) { n := new(Node); n.left = l; l.left = n }

// @Verif requires n >= 0
// @Verif ensures is_tree(result)
chain_wrong :: proc(n: int) -> ^Node { first := new(Node); last := first; for i in 0..<n { first = new_clone(Node{key = i, left = first}); last.left = first }; return first }

main :: proc() {
	assert(!same_wrong() && mixed_wrong(false) == 3)
	x := Node{key = 1}
	calls_wrong(&x, &x)
	assert(x.left != nil)
	back_wrong(&x)
	assert(x.left.left == &x)
}
