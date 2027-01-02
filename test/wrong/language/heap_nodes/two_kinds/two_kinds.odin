package two_kinds

Owner :: struct {
	name:  int,
	first: ^Item `verif:"heap"`,
}

Item :: struct {
	value: int `verif:"heap"`,
	owner: ^Owner,
	next:  ^Item,
}

Plain :: struct { value: int }

Loose :: struct {
	plain: ^Plain,
	next:  ^Loose `verif:"heap"`,
}

/* @Verif
list :: pred(x: ^Item) { x == nil || list(x.next) }
owned :: pred(x: ^Item) { x == nil || x.owner != nil && x.owner.name > 0 && owned(x.next) }
unasked :: pred(x: ^Item) { x == nil || x.next.value > 0 && unasked(x.next) }
*/

// @Verif requires a != nil && b != nil
// @Verif ensures a.name == old(a.name)
rename_wrong :: proc(a, b: ^Owner) { b.name = old_name(b) + 1 }

// @Verif requires b != nil
// @Verif ensures result == b.name
old_name :: proc(b: ^Owner) -> int { return b.name }

// @Verif requires a != nil && b != nil && a.first != nil && b.first != nil && a != b
// @Verif ensures a.first.value == old(a.first.value)
shared_wrong :: proc(a, b: ^Owner) { b.first.value = 1 }

// @Verif requires o != nil && i != nil && list(o.first)
// @Verif ensures list(o.first)
add_wrong :: proc(o: ^Owner, i: ^Item) { i.next = o.first; o.first = i }

// The name of an owner changes, and owned() looks at it.
// @Verif requires owned(x) && o != nil
// @Verif ensures owned(x)
through_the_owner_wrong :: proc(x: ^Item, o: ^Owner) { o.name = 0 }

// @Verif requires owned(x)
// @Verif ensures !visits(owned(x), nil)
two_kinds_wrong :: proc(x: ^Item) {}

// @Verif requires unasked(x)
// @Verif ensures !visits(unasked(x), nil)
unasked_wrong :: proc(x: ^Item) {}

// @Verif ensures visits(x)
nothing_to_visit_wrong :: proc(x: ^Item) {}

// Nothing is known about what 'plain' leads to if somebody else changes it.
// @Verif requires x != nil && x.plain != nil
// @Verif ensures result == x.plain.value
without_a_tag_wrong :: proc(x: ^Loose) -> int { return x.plain.value }

main :: proc() {
	a: Owner
	rename_wrong(&a, &a)
	assert(a.name == 1)
	i: Item
	a.first = &i
	b := a
	shared_wrong(&a, &b)
	assert(i.value == 1)
	add_wrong(&a, &i)
	assert(i.next == &i)
	a.name = 1
	j := Item{owner = &a}
	through_the_owner_wrong(&j, &a)
	assert(j.owner.name == 0)
}
