package pointers_to_pointers

// A pointer to a variable that is a pointer itself. What can be written through it is this variable.

Node :: struct {
	key: int,
	left:  ^Node `verif:"heap"`,
	right: ^Node `verif:"heap"`,
	left_thread, right_thread: bool,
}

// @Verif requires p != nil
// @Verif ensures p^ == nil
forget :: proc(p: ^^int) { p^ = nil }

// @Verif ensures result == nil
forgotten :: proc() -> ^int {
	q: ^int
	forget(&q)
	return q
}

// @Verif requires p != nil && p^ != nil && p^^ != nil
// @Verif ensures result == p^^^
deep :: proc(p: ^^^int) -> int { return p^^^ }

// @Verif ensures result == (0 if p == nil else 1 if p^ == nil else 2)
depth :: proc(p: ^^int) -> int {
	if p == nil { return 0 }
	if p^ == nil { return 1 }
	return 2
}

// @Verif requires p != nil && q != nil
// @Verif ensures p^ == old(q^) && q^ == old(p^)
swap :: proc(p, q: ^^Node) { p^, q^ = q^, p^ }

// @Verif requires p != nil && p^ != nil
// @Verif ensures p^ == old(p^.right)
step :: proc(p: ^^Node) { p^ = p^.right }

// @Verif requires p != nil && p^ != nil
// @Verif ensures p^.key == key && p^ == old(p^)
mark :: proc(p: ^^Node, key: int) { p^.key = key }

// @Verif requires n != nil && n.right != nil
// @Verif ensures result == n.right && result.key == 4
second :: proc(n: ^Node) -> ^Node {
	at, other := n, n.left
	swap(&at, &other)
	swap(&at, &other)
	step(&at)
	mark(&at, 4)
	return at
}

/*
It goes through the tree in order and carries the node before this one along. So every empty link gets a thread to a neighbour. That it ends
isn't said here: that needs a tree, and there are circles too.
@Verif
requires previous != nil
ensures current == nil ==> previous^ == old(previous^)
ensures current != nil ==> previous^ != nil
*/
thread_tree :: proc(previous: ^^Node, current: ^Node) {
	if current == nil { return }
	thread_tree(previous, current.left)
	if current.left == nil {
		current.left = previous^
		current.left_thread = true
	}
	current.right_thread = current.right == nil
	if previous^ != nil && previous^.right == nil { previous^.right = current }
	previous^ = current
	thread_tree(previous, current.right)
}

main :: proc() {
	x := 3
	p := &x
	q := &p
	assert(deep(&q) == 3 && depth(q) == 2 && depth(nil) == 0 && forgotten() == nil)
	a, c := Node{key = 1}, Node{key = 3}
	b := Node{key = 2, left = &a, right = &c}
	previous: ^Node
	thread_tree(&previous, &b)
	assert(previous == &c && a.right == &b && c.left == &b && a.left_thread && !b.left_thread)
	assert(second(&b) == &c && c.key == 4)
}
