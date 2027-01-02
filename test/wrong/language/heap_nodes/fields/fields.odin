package fields

// Two pointers can lead to the same node.

Color :: enum { Red, Black }

V :: struct { x, y: int }

Node :: struct {
	color: Color,
	size: u8,
	weight: f64,
	name: string,
	at: V,
	cells: [3]int,
	set: bit_set[Color],
	n: int,
	marked: bool,
	next: ^Node `verif:"heap"`,
}

// @Verif requires x != nil && x.next != nil
// @Verif ensures x.next.color == old(x.next.color)
paint_wrong :: proc(x: ^Node) { x.color = .Red }

// @Verif requires x != nil
// @Verif ensures x.size > old(x.size)
grow_wrong :: proc(x: ^Node) { x.size += 1 }

// @Verif requires x != nil && y != nil
// @Verif ensures y.at == old(y.at)
at_wrong :: proc(x, y: ^Node) { x.at = V{1, 2} }

// @Verif requires x != nil && y != nil && x != y
// @Verif ensures y.at == old(y.at) && x.at.x == 1
at :: proc(x, y: ^Node) { x.at = V{1, 2} }

// @Verif requires x != nil
// @Verif ensures x.at.x == old(x.at.x)
inner_wrong :: proc(x: ^Node) { x.at.x = 5 }

// @Verif requires x != nil
// @Verif ensures x.cells[1] == 5 && x.cells[0] == old(x.cells[0])
cells :: proc(x: ^Node) { x.cells[1] = 5 }

main :: proc() {
	a: Node
	a.next, a.color, a.size = &a, .Black, 255
	paint_wrong(&a)
	grow_wrong(&a)
	assert(a.next.color == .Red && a.size == 0)
}
