package found_lemmas

Node :: struct {
	key:  int,
	next: ^Node `verif:"heap"`,
}

// What it says about its first node isn't true for the others, so the lemma that is guessed from it is false.
/* @Verif
counted :: pred(x: ^Node, from: int) { x == nil || x.key == from && counted(x.next, from + 1) }
sorted :: pred(x: ^Node, low: int) { x == nil || low <= x.key && sorted(x.next, x.key) }
*/

// @Verif requires counted(x, 0) && x != nil && x.next != nil && 0 <= x.key && x.next.key < 100
// @Verif ensures result == 0
second_wrong :: proc(x: ^Node) -> int { return x.next.key }

// @Verif requires sorted(x, 0) && n != nil && n.key >= 0 && !visits(sorted(x, 0), n)
// @Verif ensures sorted(result, 0)
in_front_wrong :: proc(x, n: ^Node) -> ^Node { n.next = x; return n }

// @Verif requires sorted(x, 0) && n != nil && n.key == 0
// @Verif ensures sorted(result, 0)
maybe_inside_wrong :: proc(x, n: ^Node) -> ^Node { n.next = x; return n }

main :: proc() {
	b := Node{key = 1}
	a := Node{key = 0, next = &b}
	assert(second_wrong(&a) == 1)
	n := Node{key = 5}
	c := in_front_wrong(&a, &n)
	assert(c.key > c.next.key)
	first := Node{key = 0}
	d := maybe_inside_wrong(&first, &first)
	assert(d.next == d)
}
