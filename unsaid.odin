package main

import "core:fmt"
import "core:odin/ast"
import "core:time"

/*
WHAT NOBODY HAS SAID

A procedure that calls itself knows about these calls only what its own clauses say:

	ensures is_sorted(a, i, j + 1)
	slow_sort :: proc(a: []int, i, j: int)

That is right, but it says neither that the rest of a stays what it was, nor that the numbers are still the same ones, and without that there is no
proof. So if there is none, then it is tried again with one clause more, for each part of a that its clauses are about:

	ensures is_permutation(old(a), a, i, j + 1)     if all that it does to a is swapping elements, and otherwise
	modifies a[i:j + 1]

It has to be proved like all the others. Callers don't know about it, because they can only rely on what is written.
*/

Part_Of_Slice :: struct { low, high: ^Ast_Node }

unsaid_clauses :: proc(theorem: ^Theorem) -> []Clause {
	found: [dynamic]Clause
	if !theorem.needs[theorem] || theorem.trusted || theorem.lit.body == nil || says_what_it_writes(theorem) do return nil
	line := line_of(theorem)
	for param in theorem.params do if param.type.kind == .Slice && theorem.changed[param.name] && !theorem.resized[param.name] {
		name :: proc(line: int, text: string) -> ^Ast_Node { return make_node(.Ident, line, text) }
		swaps := only_swaps(theorem, param.name)
		for part in parts_in_clauses(theorem, param.name) {
			clause := Clause{type = .Ensures if swaps else .Modifies, line = line}
			if swaps {
				if is_about_the_order(theorem, param.name, part) do continue
				clause.prop = make_node(.Func, line, "is_permutation", make_node(.Func, line, "old", name(line, param.name)), name(line, param.name), part.low, part.high)
			} else {
				clause.prop = make_node(.List, line, "modifies", make_node(.Part, line, "[", name(line, param.name), part.low, part.high))
				for other in theorem.params do if other.name != param.name && theorem.changed[other.name] do append(&clause.prop.children, name(line, other.name))
			}
			clause.text = fmt.aprintf("%s %s", "ensures" if swaps else "modifies", text_of_new_node(clause.prop))
			append(&found, clause)
		}
	}
	return found[:]
}

// It is there already.
is_about_the_order :: proc(theorem: ^Theorem, name: string, part: Part_Of_Slice) -> bool {
	for clause in theorem.spec.clauses do if clause.type == .Ensures do for node in conjuncts_of_node(clause.prop) {
		if is_call(node) && node.text == "is_permutation" && len(node.children) == 4 && text_of_new_node(node.children[2]) == text_of_new_node(part.low) && text_of_new_node(node.children[3]) == text_of_new_node(part.high) do return true
	}
	return false
}

// is_permutation(old(a), a) and is_permutation(old(a[i:j + 1]), a[i:j + 1]) say nothing that is_permutation(old(a), a, i, j + 1) doesn't say too. Both
// together are only more work at every call.
says_less_about_the_order :: proc(said, new: ^Ast_Node) -> bool {
	if !is_call(said) || said.text != "is_permutation" || len(said.children) != 2 do return false
	old, now := first(said), last(said)
	if !is_call(old) || old.text != "old" || text_of_new_node(first(old)) != text_of_new_node(now) do return false
	a, low, high := text_of_new_node(new.children[1]), text_of_new_node(new.children[2]), text_of_new_node(new.children[3])
	if now.type != .Part do return text_of_new_node(now) == a
	return text_of_new_node(first(now)) == a && text_of_new_node(now.children[1]) == low && text_of_new_node(now.children[2]) == high
}

// i and j + 1 in is_sorted(a, i, j + 1), in 'forall k in i..=j :: a[k] > 0' and in a[i:j + 1]
parts_in_clauses :: proc(theorem: ^Theorem, name: string) -> []Part_Of_Slice {
	Search :: struct { theorem: ^Theorem, name: string, found: [dynamic]Part_Of_Slice }
	add :: proc(s: ^Search, low, high: ^Ast_Node) {
		for end in ([2]^Ast_Node{low, high}) do for node in nodes_in(end) {
			is_number := false
			for param in s.theorem.params do is_number ||= param.name == node.text && param.type.kind == .Int
			if node.type == .Ident && !is_number || node.type != .Ident && node.type != .Int && node.id != .Plus && node.id != .Minus do return
		}
		text := [2]string{text_of_new_node(low), text_of_new_node(high)}
		for other in s.found do if text_of_new_node(other.low) == text[0] && text_of_new_node(other.high) == text[1] do return
		append(&s.found, Part_Of_Slice{low, high})
	}
	s := Search{theorem = theorem, name = name}
	for clause in theorem.spec.clauses do if clause.type == .Ensures do for node in ([2]^Ast_Node{clause.prop, with_bodies_of_preds(clause.prop)}) do for part in nodes_in(node) {
		is_it :: proc(node: ^Ast_Node, name: string) -> bool { return node.type == .Ident && node.text == name }
		if is_call(part) do for child, i in part.children do if is_it(child, name) && i + 2 < len(part.children) do add(&s, part.children[i+1], part.children[i+2])
		if part.type == .Part && is_it(first(part), name) do add(&s, part.children[1], part.children[2])
		if part.type == .Forall && mentions(part, name) do for var in variables_of(part) do if var.type_name.name == IN_RANGE {
			add(&s, first(var), join_nodes(.Plus, last(var), make_node(.Int, var.line, "1")) if .Inclusive in var.traversal_flags else last(var))
		}
	}
	return s.found[:]
}

// As far as one can see it. If it isn't so, then it isn't proved.
only_swaps :: proc(theorem: ^Theorem, name: string) -> bool {
	for assign in find_all(theorem.lit.body, ^ast.Assign_Stmt) {
		is_its := false
		for left in assign.lhs {
			inner := left
			for index in find_all(left, ^ast.Index_Expr) do inner = index.expr
			is_its ||= plain_name(inner) == name && inner != left
		}
		if !is_its do continue
		if assign.op.text != "=" || len(assign.lhs) != 2 || len(assign.rhs) != 2 do return false
		if code_of(assign.lhs[0]) != code_of(assign.rhs[1]) || code_of(assign.lhs[1]) != code_of(assign.rhs[0]) do return false
	}
	return true
}

prove_with_unsaid :: proc(work: ^time.Duration) -> bool {
	theorem := verifier.theorem
	said := len(theorem.spec.clauses)
	verifier.helper = {} // its numbers for the checks are the ones from before
	verifier.takes_its_time = true // there are one or two clauses to try, and not dozens as for a loop
	defer verifier.takes_its_time = false
	begin := position_in_log()
	for clause in unsaid_clauses(theorem) {
		append(&theorem.spec.clauses, clause)
		for &other in theorem.spec.clauses[:said] do other.follows = clause.type == .Ensures && says_less_about_the_order(other.prop, clause.prop)
		theorem.how = {}
		is_proved := execute_again() && prove_checks(true, work)
		about := take_messages(begin)
		if options.attempts do log_line("  %s: %s with '%s', which nobody has written", theorem.name, "proved" if is_proved else "not proved", clause.text)
		if is_proved {
			add_messages(log_entry, about)
			tell(.Found, line_of(theorem), theorem.name, "%s", clause.text)
			return true
		}
		resize(&theorem.spec.clauses, said)
		for &other in theorem.spec.clauses do other.follows = false
	}
	return false
}
