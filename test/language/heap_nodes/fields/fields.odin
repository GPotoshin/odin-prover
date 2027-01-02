package fields

// Every type that a field can have in a node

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

// @Verif requires x != nil && x.next != nil && x.next != x
// @Verif ensures x.color == .Red && x.next.color == old(x.next.color) && x.size == 7 && x.name == "a" && x.next.name == old(x.next.name)
paint :: proc(x: ^Node) { x.color = .Red; x.size = 7; x.name = "a" }

// @Verif requires x != nil
// @Verif ensures result
both :: proc(x: ^Node) -> bool { switch x.color { case .Red: return true; case .Black: return true }; return false }

// @Verif requires x != nil && x.size < 255
// @Verif ensures x.size == old(x.size) + 1
grow :: proc(x: ^Node) { x.size += 1 }

// @Verif requires x != nil
// @Verif ensures result <= 255
small :: proc(x: ^Node) -> int { return int(x.size) }

// @Verif requires x != nil && y != nil && x != y
// @Verif ensures x.color == old(y.color) && y.color == old(x.color)
swap :: proc(x, y: ^Node) { x.color, y.color = y.color, x.color }

// @Verif requires x != nil && y != nil && x != y
// @Verif ensures y.at == old(y.at) && x.at.x == 1
at :: proc(x, y: ^Node) { x.at = V{1, 2} }

// @Verif requires x != nil
// @Verif ensures x.at.x == 5 && x.at.y == old(x.at.y)
inner :: proc(x: ^Node) { x.at.x = 5 }

// @Verif requires x != nil
// @Verif ensures x.cells[1] == 5 && x.cells[0] == old(x.cells[0])
cells :: proc(x: ^Node) { x.cells[1] = 5 }

// @Verif requires x != nil
// @Verif ensures .Black in x.set
add :: proc(x: ^Node) { x.set += {.Black} }

// @Verif requires x != nil && x.weight == 1.5
// @Verif ensures x.weight == 3
double :: proc(x: ^Node) { x.weight *= 2 }

main :: proc() {
	a, b: Node
	a.next, a.color = &b, .Black
	paint(&a)
	assert(a.color == .Red && a.size == 7)
	swap(&a, &b)
	inner(&a)
	cells(&a)
	add(&a)
	a.weight = 1.5
	double(&a)
	assert(a.color == .Red && a.at.x == 5 && a.cells[1] == 5 && .Black in a.set && a.weight == 3)
}
