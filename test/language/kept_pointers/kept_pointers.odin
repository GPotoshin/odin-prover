package kept_pointers

// 'first' gets a pointer to a tree and returns one to a node. No node leads to a tree, so the tree is still only what 'count_and_take' writes to it.

Node :: struct { key: int, next: ^Node `verif:"heap"` }
Tree :: struct { root: ^Node, count: int }

// @Verif requires t != nil && t.root != nil
// @Verif ensures result == t.root
first :: proc(t: ^Tree) -> ^Node { return t.root }

// @Verif requires t != nil && t.root != nil && t.count < max(int)
// @Verif ensures result == t.root && t.count == old(t.count) + 1
count_and_take :: proc(t: ^Tree) -> ^Node {
	n := first(t)
	t.count += 1
	return n
}

main :: proc() {
	t := Tree{root = new(Node), count = 4}
	assert(count_and_take(&t) == t.root && t.count == 5)
}
