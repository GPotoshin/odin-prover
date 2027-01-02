package pointers_to_pointers

Node :: struct {
	key: int,
	left:  ^Node `verif:"heap"`,
	right: ^Node `verif:"heap"`,
}

// @Verif requires p != nil && p^ != nil
// @Verif ensures p^ != nil
step_wrong :: proc(p: ^^Node) { p^ = p^.right }

// @Verif ensures true
nothing_there_wrong :: proc(p: ^^int) -> int { return p^^ }

// @Verif requires p != nil
// @Verif ensures true
only_the_first_wrong :: proc(p: ^^int) -> int { return p^^ }

// @Verif requires p != nil && p^ != nil
// @Verif ensures p^^ == old(p^^)
behind_both_wrong :: proc(p: ^^int) { p^^ = 5 }

// @Verif requires p != nil && q != nil
// @Verif ensures p^ != nil && p^^ == q^
keep :: proc(p: ^^int, q: ^int) { p^ = q }

// @Verif ensures result == 1
keeps_wrong :: proc() -> int {
	x := 1
	q: ^int
	keep(&q, &x)
	x = 2
	return q^
}

// @Verif requires p != nil && n != nil
// @Verif ensures p^ == nil && n.left == old(n.left)
only_this :: proc(p: ^^Node, n: ^Node) { p^ = nil }

// @Verif requires n != nil
// @Verif ensures n.left == old(n.left)
a_link_wrong :: proc(n: ^Node) { only_this(&n.left, n) }

// @Verif requires p != nil && q != nil
// @Verif ensures p^ == old(q^) && q^ == old(p^)
swap :: proc(p, q: ^^Node) { p^, q^ = q^, p^ }

// @Verif ensures result == a
swapped_wrong :: proc(a, b: ^Node) -> ^Node {
	x, y := a, b
	swap(&x, &y)
	return x
}

main :: proc() {}
