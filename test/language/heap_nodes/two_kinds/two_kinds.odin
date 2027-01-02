package two_kinds

// Nodes that lead to nodes of another struct, and these lead back.

Owner :: struct {
	name:  int,
	first: ^Item `verif:"heap"`,
}

Item :: struct {
	value: int `verif:"heap"`,
	owner: ^Owner,
	next:  ^Item,
}

/* @Verif
list :: pred(x: ^Item) { x == nil || list(x.next) }
belong :: pred(x: ^Item, o: ^Owner) { x == nil || x.owner == o && belong(x.next, o) }
*/

// @Verif requires o != nil && o.first != nil
// @Verif ensures o.first.value == v && o.name == old(o.name)
set_first :: proc(o: ^Owner, v: int) { o.first.value = v }

// @Verif requires o != nil && i != nil && list(o.first) && belong(o.first, o)
// @Verif requires !visits(list(o.first), i) && !visits(belong(o.first, o), i)
// @Verif ensures o.first == i && list(i) && belong(i, o)
add :: proc(o: ^Owner, i: ^Item) {
	i.owner = o
	i.next = o.first
	o.first = i
}

// @Verif requires a != nil && b != nil && a != b
// @Verif ensures a.name == old(a.name) && b.name == n
rename :: proc(a, b: ^Owner, n: int) { b.name = n }

// The name is a field of another struct, so no item can change.
// @Verif requires o != nil && list(x)
// @Verif ensures list(x) && o.name == 3
only_the_owner :: proc(o: ^Owner, x: ^Item) { o.name = 3 }

// @Verif requires o != nil && list(o.first)
// @Verif ensures list(o.first) && o.first.value == v && o.first.next == old(o.first)
new_first :: proc(o: ^Owner, v: int) {
	i := new(Item)
	i.value = v
	i.next = o.first
	o.first = i
}

main :: proc() {
	a, b: Owner
	x, y: Item
	add(&a, &x)
	add(&a, &y)
	assert(a.first == &y && y.next == &x && x.owner == &a && x.next == nil)
	set_first(&a, 7)
	assert(y.value == 7 && a.name == 0)
	rename(&a, &b, 5)
	assert(a.name == 0 && b.name == 5)
	only_the_owner(&b, &x)
	assert(b.name == 3)
	new_first(&b, 9)
	assert(b.first.value == 9 && b.first.next == nil)
	free(b.first)
}
