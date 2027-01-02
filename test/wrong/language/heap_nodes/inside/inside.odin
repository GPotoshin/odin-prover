package inside

// The same part by another way

V :: struct { x, y: int }

Node :: struct {
	at: V,
	cells: [3]int,
	next: ^Node `verif:"heap"`,
}

// @Verif requires x != nil
// @Verif ensures x.at.x == old(x.at.x)
inner_wrong :: proc(x: ^Node) { n := x; n.at.x = 5 }

// @Verif requires x != nil
// @Verif ensures x.at.x == 5 && x.at.y == old(x.at.y)
inner :: proc(x: ^Node) { n := x; n.at.x = 5 }

// @Verif requires x != nil
// @Verif ensures x.cells[1] == 5 && x.cells[0] == old(x.cells[0])
cells :: proc(x: ^Node) { n := x; n.cells[1] = 5 }

// @Verif requires x != nil
// @Verif ensures x.cells[1] == old(x.cells[1])
cells_wrong :: proc(x: ^Node) { n := x; n.cells[1] = 5 }

// @Verif requires x != nil && 0 <= n
// @Verif ensures x.at.x == old(x.at.x)
loop_wrong :: proc(x: ^Node, n: int) { for i in 0..<n do x.at.x = 5 }

// @Verif requires x != nil
// @Verif ensures x.at == old(x.at)
calls_wrong :: proc(x: ^Node) { inner(x) }

// @Verif requires x != nil
// @Verif ensures x.at.x == old(x.at.x)
pointer_wrong :: proc(x: ^Node) { p := &x.at; p.x = 5 }

// @Verif requires x != nil
// @Verif ensures x.at.x == old(x.at.x)
number_wrong :: proc(x: ^Node) { p := &x.at.x; p^ = 5 }

// @Verif requires x != nil && x.next != nil
// @Verif ensures x.at == old(x.at)
whole_wrong :: proc(x: ^Node) { x^ = x.next^ }

// @Verif requires x != nil
// @Verif ensures x.cells[1] == old(x.cells[1])
each_wrong :: proc(x: ^Node) { for &c in x.cells do c = 1 }

// @Verif requires x != nil
// @Verif ensures x.cells[1] == old(x.cells[1])
slice_wrong :: proc(x: ^Node) { s := x.cells[:]; s[1] = 7 }

set :: proc(v: ^V) { v.x = 9 }

// @Verif requires x != nil
// @Verif ensures x.at.x == old(x.at.x)
given_wrong :: proc(x: ^Node) { set(&x.at) }

// @Verif requires x != nil
// @Verif ensures x.at.x == old(x.at.x)
swap_wrong :: proc(x: ^Node) { x.at.x, x.at.y = x.at.y, x.at.x }

main :: proc() {
	a: Node
	a.at = V{1, 2}
	swap_wrong(&a)
	assert(a.at.x == 2)
	given_wrong(&a)
	assert(a.at.x == 9)
	slice_wrong(&a)
	assert(a.cells[1] == 7)
}
