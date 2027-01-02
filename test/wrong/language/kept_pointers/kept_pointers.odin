package kept_pointers

// Each of these gets a pointer to a tree and returns something that leads back into it. So the write to the tree also changes that.

Tree :: struct { count: int, last: Part }
Part :: struct { x: int }
Holder :: struct { tree: ^Tree }

part :: proc(t: ^Tree) -> ^Part { return &t.last }
count :: proc(t: ^Tree) -> ^int { return &t.count }
hold :: proc(t: ^Tree) -> Holder { return {t} }

// @Verif requires t != nil && t.last.x == 0
// @Verif ensures result == 0
part_wrong :: proc(t: ^Tree) -> int {
	p := part(t)
	t.last.x = 1
	return p.x
}

// @Verif requires t != nil && t.count == 0
// @Verif ensures result == 0
count_wrong :: proc(t: ^Tree) -> int {
	p := count(t)
	t.count = 1
	return p^
}

// @Verif requires t != nil && t.count == 0
// @Verif ensures result == 0
holder_wrong :: proc(t: ^Tree) -> int {
	h := hold(t)
	t.count = 1
	return h.tree.count
}

main :: proc() {
	t: Tree
	assert(part_wrong(&t) == 1 && count_wrong(&t) == 1)
	t.count = 0
	assert(holder_wrong(&t) == 1)
}
