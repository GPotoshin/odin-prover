package main

import "core:fmt"
import "core:slice"

/*
PREDS THAT ONLY COUNT

	is_sorted :: pred(a: []int, l, u: int) { l + 1 >= u || a[l] <= a[l + 1] && is_sorted(a, l + 1, u) }

is the same as

	is_sorted :: pred(a: []int, l, u: int) { l + 1 >= u || forall k in l..<u - 1 :: a[k] <= a[k + 1] }

and for the second one nobody needs an induction. So the first one is read like that, if nothing but one number changes from call to call, by one, until
it has come to an end that stays the same. It can also count down.
*/
read_as_forall :: proc(pred: ^Pred) {
	if !pred.recursive || pred.is_opaque || pred.body == nil || pred.requires != nil || pred.result.name != "bool" || !is_just_a_name(pred.result) do return
	ends, goes_on: ^Ast_Node
	body := pred.body
	is_true :: proc(node: ^Ast_Node) -> bool { return node.type == .Ident && node.text == "true" }
	is_opposite := false
	switch {
	case body.id == .Or:                                 ends, goes_on = first(body), last(body)
	case body.id == .Implies:                            ends, goes_on, is_opposite = first(body), last(body), true
	case body.type == .If && is_true(body.children[1]):  ends, goes_on = first(body), last(body)
	case body.type == .If && is_true(last(body)):        ends, goes_on, is_opposite = first(body), body.children[1], true
	case: return
	}
	// Exactly one call, and it only has another number
	call: ^Ast_Node
	says: ^Ast_Node
	for part in conjuncts_of_node(goes_on) {
		if uses_pred(part, pred) && call == nil && len(part.children) == len(pred.params) do call = part
		else do says = join_nodes(.And, says, part)
	}
	if call == nil || says == nil do return
	for part in slice.concatenate([][]^Ast_Node{nodes_in(ends), nodes_in(says), nodes_in(call)[1:]}) do if uses_pred(part, pred) do return
	counted := -1
	for child, i in call.children do if child.type != .Ident || child.id != .None || child.text != pred.params[i] {
		if counted >= 0 do return
		counted = i
	}
	if counted < 0 do return
	name, type, next := pred.params[counted], pred.types[counted], call.children[counted]
	if !is_exact_type(type) && !(type.name == "int" && is_just_a_name(type)) do return
	if next.id != .Plus && next.id != .Minus || len(next.children) != 2 || first(next).type != .Ident || first(next).text != name || last(next).type != .Int || last(next).text != "1" do return
	goes_up := next.id == .Plus

	is_taken :: proc(pred: ^Pred, name: string) -> bool {
		for part in nodes_in(pred.body) do if part.text == name do return true
		return slice.contains(pred.params[:], name)
	}

	// The end: l + 1 >= u, and not l == u, because nobody knows what happens behind that
	id, left, right := ends.id, (^Ast_Node)(nil), (^Ast_Node)(nil)
	#partial switch ends.id {
	case .Less, .Leq, .Gtr, .Geq: left, right = first(ends), last(ends)
	case .Eq, .Neq: // a Nat that counts down to 0
		if type.name != "Nat" || goes_up || (ends.id == .Neq) != is_opposite || last(ends).type != .Int || last(ends).text != "0" do return
		id, left, right, is_opposite = .Leq, first(ends), last(ends), false
	case: return
	}
	TURNED := #partial [Node_Id]Node_Id{.Less = .Gtr, .Leq = .Geq, .Gtr = .Less, .Geq = .Leq}
	OPPOSITE := #partial [Node_Id]Node_Id{.Less = .Geq, .Leq = .Gtr, .Gtr = .Leq, .Geq = .Less}
	if is_opposite do id = OPPOSITE[id]
	if mentions(right, name) do left, right, id = right, left, TURNED[id]
	if mentions(right, name) || (id == .Geq || id == .Gtr) != goes_up do return
	more: ^Ast_Node // of 'l + 1'
	if (left.id == .Plus || left.id == .Minus) && len(left.children) == 2 && last(left).type == .Int do left, more = first(left), left
	if left.type != .Ident || left.text != name do return
	if more != nil do right = join_nodes(.Minus if more.id == .Plus else .Plus, right, last(more))

	line := pred.place.line
	index := "k"
	for i := 2; is_taken(pred, index); i += 1 do index = fmt.aprintf("k_%d", i)
	var := make_node(.Var, line, index)
	var.type_name.name = IN_RANGE
	here, k := make_node(.Ident, line, name), make_node(.Ident, line, index)
	low, high, one := here, right, make_node(.Int, line, "1")
	if goes_up do var.traversal_flags += {.Inclusive} if id == .Gtr else {}
	else do low, high = right if id == .Leq else join_nodes(.Minus, right, one), here // k is one less, because a[u - 1] is what such a pred is about
	append(&var.children, copy_of_tree(low), copy_of_tree(high))
	limits := join_nodes(.And, join_nodes(.Leq, copy_of_tree(low), k), join_nodes(.Leq if .Inclusive in var.traversal_flags else .Less, copy_node(k), copy_of_tree(high)))
	all := make_node(.Forall, line, "forall", var, join_nodes(.Implies, limits, with_value(says, name, copy_node(k)) if goes_up else without_detours(with_value(says, name, join_nodes(.Plus, copy_node(k), one)))))
	pred.body = join_nodes(.Or, opposite_of(ends) if body.id == .Implies || body.type == .If && is_true(last(body)) else ends, all)
	pred.recursive, pred.decreases = false, nil
}

// k + 1 - 1
without_detours :: proc(node: ^Ast_Node) -> ^Ast_Node {
	nothing := 0
	return rewritten(node, &nothing, proc(_: ^int, node: ^Ast_Node) -> bool {
		if node.id != .Minus || len(node.children) != 2 || first(node).id != .Plus || len(first(node).children) != 2 || last(node).type != .Int || last(first(node)).type != .Int || last(node).text != last(first(node)).text do return false
		node^ = first(first(node))^
		return true
	})
}
