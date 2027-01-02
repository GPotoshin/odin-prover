package inside

// A part of a field

V :: struct { x, y: int }

Node :: struct {
	at: V,
	cells: [3]int,
	next: ^Node `verif:"heap"`,
}

// @Verif requires x != nil
// @Verif ensures x.at.x == 5 && x.at.y == old(x.at.y)
inner :: proc(x: ^Node) { n := x; n.at.x = 5 }

// @Verif requires x != nil && x.next != nil && x.next != x
// @Verif ensures x.next.at.x == 5 && x.at == old(x.at)
deeper :: proc(x: ^Node) { x.next.at.x = 5 }

// @Verif requires x != nil
// @Verif ensures x.cells[1] == 5 && x.cells[0] == old(x.cells[0])
cells :: proc(x: ^Node) { n := x; n.cells[1] = 5 }

// @Verif requires x != nil && 0 <= n
// @Verif ensures n == 0 || x.at.x == 5
loop :: proc(x: ^Node, n: int) { for i in 0..<n do x.at.x = 5 }

main :: proc() {
	a, b: Node
	a.next = &b
	inner(&a)
	deeper(&a)
	cells(&a)
	assert(a.at.x == 5 && b.at.x == 5 && a.cells[1] == 5)
}
