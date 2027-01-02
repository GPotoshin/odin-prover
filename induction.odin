package main

import "core:fmt"
import "core:slice"
import "core:strconv"
import "z3"

/*
There is only one induction here. Something has a size, which is a number that isn't negative, and whatever is said about it may be
assumed for everything that is smaller. The steps from k to k + 1, two at once, pairs of numbers, lists and trees are all the same, only
the size is another one:

	a number     itself
	a list       how many nodes there are one after another at most, see depth_of()
	a set        with how many steps something got into a pred like path(), see declare_set()
	several      the first one that isn't the same has to be smaller, or all of them together

A lemma has it as an assumption, and a loop and a procedure that calls itself have to make something smaller, so that they come to an end.

Lemmas about preds that use each other, like value() and values(), can be proved together: each may assume all of them for something smaller. That is a single
induction too, over all of what they are about, so what gets smaller is fixed for each lemma, and none counts before all are proved.

A lemma with two numbers can have more than one induction, and nobody knows before which one works. Each of its checks belongs to one of them, and only
if all checks are proved with the same one then so is the lemma. With two at once 'it is right for a smaller x and any y' and 'it is right for a smaller y
and any x' would lead from (1, 0) to (0, 1) and back, and prove what isn't true.
*/

Induction :: struct {
	by: ^Ast_Node, // what gets smaller, like in a decreases
	closed, open: Term, // what may be assumed. In a closed one nothing makes new terms, which is enough most of the time
	one_less: Term, // what it says about n - 1, without a forall
	depths: Term, // what is known about the depths in there
}

Smaller :: struct {
	decreases: ^Ast_Node,
	than: []Term,
}

evaluate_measure :: proc(list: ^Ast_Node, scope: ^Scope) -> (measure: []Term, ok: bool) {
	values: [dynamic]Term
	for node in list.children {
		if node.type == .List {
			size := int_const(0)
			for part in evaluate_measure(node, scope) or_return do size = add(size, if_then_else(less(part, int_const(0)), int_const(0), part))
			append(&values, size)
			continue
		}
		value := evaluate_node(node, scope) or_return
		if value.kind == .Bool do for pred in verifier.preds do if pred.is_set && is_application(value.ast) && (function_of(value.ast) == pred.open_declaration || function_of(value.ast) == pred.closed_declaration) {
			value = int_value(least_steps(pred, arguments(value.ast)) if .Least in node.traversal_flags else apply(pred.steps, ..arguments(value.ast)))
		}
		#partial switch value.kind {
		case .Int:     append(&values, value.ast)
		case .Sized:   append(&values, to_zahl(value).ast)
		case .Pointer, .Union: append(&values, depth_of(value))
		case: return {}, clause_error(node, "only a number without a fraction, a pointer, a union or a recursive set can get smaller")
		}
	}
	return values[:], true
}

// The first number that isn't the same has to be smaller. If all are the same then the shorter list is, so (f) comes before (f, 0).
is_smaller :: proc(new, old: []Term) -> Term {
	smaller := true_formula if len(new) < len(old) else false_formula
	#reverse for _, i in new[:min(len(new), len(old))] {
		// Two unsigned words of the same width are already non-negative.
		// Comparing them directly avoids a bit-vector to integer conversion.
		a, b := verifier.unsigned_numbers[new[i]], verifier.unsigned_numbers[old[i]]
		if a != nil && b != nil && sort_in(a) == sort_in(b) {
			smaller = or(z3.mk_bvult(z3_context, a, b), and(equal(a, b), smaller))
		} else do smaller = or(and(less(new[i], old[i]), at_most(int_const(0), old[i])), and(equal(new[i], old[i]), smaller))
	}
	return smaller
}

must_be_smaller :: proc(state: ^State, new, old: []Term, line: int, whose: string) {
	path := state.path
	defer state.path = path
	for fact in verifier.depth_facts do assume(state, fact)
	must_be_true(state, is_smaller(new, old), line, {kind = .Smaller, whose = whose})
}

// How many pointers and unions there are one after another at most until nil. A pointer has a greater one than its fields.
depth_of :: proc(value: Value) -> Term {
	record := value.record
	arg := value.ast
	if record.depth == nil {
		sort := sort_of(value.type)
		record.depth = function(fmt.tprintf("depth_%s", record.name), {sort}, int_sort)
		x := Value{type = value.type, ast = fresh_constant("x", sort)}
		x_ast := x.ast
		depth := apply(record.depth, x_ast)
		add_fact :: proc(x, trigger, fact: Term) {
			x, trigger := x, trigger
			pattern := pattern(trigger)
			append(&verifier.depth_facts, for_all({x}, {pattern}, fact))
		}
		add_fact(x_ast, depth, at_most(int_const(0), depth))
		add_fields :: proc(whole: Value, depth: Term, part: Value, is_not_there: Term) {
			for field, i in part.record.fields {
				if field.type.record == nil || field.type.kind == .Row do continue
				inner := get_field(part, i)
				is_not_there := or(is_not_there, not(has_variant(part, i))) if part.kind == .Union else is_not_there
				if inner.kind == .Record do add_fields(whole, depth, inner, is_not_there)
				else do add_fact(whole.ast, inner.ast, or(is_not_there, less(depth_of(inner), depth)))
			}
		}
		add_fields(x, depth, x, is_nil(x))
	}
	return apply(record.depth, arg)
}

// fib(n) is about n - 1 and n - 2, so what is known about both of them is needed.
steps_of_preds :: proc(node: ^Ast_Node) -> []i64 {
	MOST :: 3
	steps: [dynamic]i64
	append(&steps, 1)
	for call in nodes_in(node) do for pred in call.meanings do if pred.recursive && pred.body != nil do for inner in nodes_in(pred.body) do if slice.contains(inner.meanings, pred) {
		for argument in inner.children do if argument.id == .Minus && last(argument).type == .Int {
			if step, is_number := strconv.parse_i64(last(argument).text); is_number && 1 <= step && step <= MOST do add_once(&steps, step)
		}
	}
	return steps[:]
}

// What the lemma says for other values of these parameters. What it requires of the others is known, because they are the same.
lemma_for :: proc(lemma: ^Pred, names: []string) -> ^Ast_Node {
	if lemma.body.id != .Implies do return lemma.body
	needed: ^Ast_Node
	for part in conjuncts_of_node(lemma.body.children[0]) do for name in names do if mentions(part, name) {
		needed = join_nodes(.And, needed, part) if needed != nil else part
		break
	}
	return join_nodes(.Implies, needed, last(lemma.body)) if needed != nil else last(lemma.body)
}

hypothesis_about :: proc(lemma: ^Pred, smaller: Smaller, scope: ^Scope, names: []string) -> (says: Term, ok: bool) {
	smaller := smaller
	some := for_all_parameters(lemma, lemma_for(lemma, names), names)
	return (evaluate_quantifier(some, last(some), scope, &smaller) or_return).ast, true
}

induction_by :: proc(way: ^Ast_Node, scope: ^Scope) -> (induction: Induction, ok: bool) {
	if way == nil do return {}, true
	induction.by, induction.depths = way, true_formula
	induction.open, _ = hypothesis_of(way, scope, false) or_return
	induction.closed, induction.one_less = hypothesis_of(way, scope, true) or_return
	for fact in verifier.depth_facts do induction.depths = and(induction.depths, fact)
	return induction, true
}

// The one that a check belongs to. All others have a nil.
induction_of :: proc(check: Check) -> (induction: Induction) {
	return verifier.inductions[check.way] if check.way < len(verifier.inductions) && !check.is_about_requires else {}
}

// The same checks once more for each of these
add_inductions :: proc(ways: []^Ast_Node) {
	be_quiet()
	count, scope := len(verifier.checks), Scope{theorem = verifier.theorem, env = verifier.entry}
	for way in ways do if induction, ok := induction_by(way, &scope); ok {
		append(&verifier.inductions, induction)
		for i in 0..<count {
			check := verifier.checks[i]
			check.way = len(verifier.inductions) - 1
			append(&verifier.checks, check)
		}
	}
}

checks_with :: proc(way: int) -> []int {
	found: [dynamic]int
	for check, i in verifier.checks do if check.way == way do append(&found, i)
	return found[:]
}

// What the lemma says about everything smaller. In a folded one nothing makes new terms, which is enough most of the time.
hypothesis_of :: proc(way: ^Ast_Node, scope: ^Scope, closed: bool) -> (says, one_less: Term, ok: bool) {
	lemma := verifier.theorem.lemma
	was_closed := scope.closed
	scope.closed = closed
	defer scope.closed = was_closed
	smaller := Smaller{way, evaluate_measure(way, scope) or_return}
	all: [dynamic]string
	for name, i in lemma.params do if !is_given(lemma.types[i]) do append(&all, name)
	says = hypothesis_about(lemma, smaller, scope, all[:]) or_return
	if names := arguments_that_change(first(way)); len(way.children) == 1 && is_call(first(way)) && len(names) < len(lemma.params) {
		says = and(says, hypothesis_about(lemma, smaller, scope, names) or_return)
	}
	// Most of the time it is used for n - 1, or for i + 1 with len(a) - i. Z3 wouldn't find that from f(n - 3), when the lemma is about f(n) and
	// f(n - 2).
	steps := steps_of_preds(lemma.body)
	is_only_name := first(way).type == .Ident
	for name, at in lemma.params do if name == first(way).text if is_only_name else len(way.children) == 1 && !is_call(first(way)) && mentions(first(way), name) && !is_given(lemma.types[at]) {
		if is_given(lemma.types[at]) do continue
		type := named_type(lemma.place, lemma.types[at]) or_return
		if type.kind != .Int do continue
		for sign in ([]i64{1} if is_only_name else {1, -1}) do for step in steps {
			less := lookup(scope.env, name)^
			less.value.ast = sub(less.value.ast, int_const(sign * step))
			append(&scope.bound, less)
			defer pop(&scope.bound)
			gets_smaller := is_smaller(evaluate_measure(way, scope) or_return, smaller.than)
			if !is_only_name && simplified(gets_smaller) == false_formula do continue
			one := implies(and(fits_type(type, less.value.ast), gets_smaller), (evaluate_node(lemma_for(lemma, {name}), scope) or_return).ast)
			one_less = and(one_less, one) if one_less != nil else one
		}
	}
	if one_less != nil do says = and(says, one_less)
	for other in verifier.theorem.together do if other != verifier.theorem {
		its := Smaller{other.way, smaller.than}
		all := for_all_parameters(other.lemma, other.lemma.body)
		says = and(says, (evaluate_quantifier(all, last(all), scope, &its) or_return).ast)
	}
	// ways(a, k) goes on with ways(with_element(a, k, c), k + 1), so it has to be right for other slices of the same length too.
	names: [dynamic]string
	for node in nodes_in(lemma.body) do if is_recursive_call(node) do for name in arguments_that_change(node) {
		if at, is_param := slice.linear_search(lemma.params[:], name); is_param && lemma.types[at].is_slice do add_once(&names, name)
	}
	if len(names) > 0 {
		for name, i in lemma.params do if !is_given(lemma.types[i]) do append(&names, name)
		says = and(says, hypothesis_about(lemma, smaller, scope, names[:]) or_return)
	}
	return says, one_less, true
}

// If a check is wrong then there is a smallest example for that: the depths of all its lists and trees and its numbers together can't be less
// (or the numbers can't be larger, if it goes up). So with 'node.next' instead of 'node' there is something in the path or the condition that
// isn't so any more. That is an induction for a check anywhere in a procedure, without a lemma.
Smaller_Value :: struct {
	type: ^Type,
	value, smaller, is_there: Term,
}

nothing_smaller :: proc(check: Check, formula: Term, goes_up: bool) -> Term {
	parts, all := parts_of(formula), true_formula
	for one in smaller_values(check, goes_up) {
		differs := not(one.is_there)
		if always, is_known := verifier.intervals[one.value]; is_known do differs = or(differs, not(is_between(one.smaller, always)))
		for part in parts do if other := replaced(part, {one.value}, {one.smaller}); other != part do differs = or(differs, not(other))
		// What is known next to the formula, like the name of a text, has to be right for the smaller one too. Otherwise that isn't an example.
		for mark in verifier.marks do if other := replaced(mark, {one.value}, {one.smaller}); other != mark do differs = or(differs, not(other))
		all = and(all, differs)
		// The numbers in real nodes fit in their types, see as_int().
		if one.type.kind == .Pointer do for field, i in one.type.record.fields {
			fits := fits_type(field.type, apply(one.type.record.pointer_getters[i], one.smaller))
			all = and(all, implies(and(one.is_there, not(is_nil({type = one.type, ast = one.smaller}))), fits))
		}
	}
	return all
}

smaller_values :: proc(check: Check, goes_up: bool) -> []Smaller_Value {
	Search :: struct {
		in_calls: [dynamic]Term,
	}
	search: Search
	for formula in ([2]Term{check.path, check.condition}) do walk_terms(formula, &search, proc(search: ^Search, term: Term) -> bool {
		if !is_application(term) || argument_count(term) == 0 do return true
		declaration := function_of(term)
		for pred in verifier.preds do if pred.recursive && (declaration == pred.open_declaration || declaration == pred.closed_declaration) {
			for argument, i in arguments(term) do if i == pred.shrinking if pred.decreases == nil else mentions(pred.decreases, pred.params[i]) {
				for part in subterms(argument) do if is_application(part) && argument_count(part) == 0 do add_once(&search.in_calls, part)
			}
		}
		return true
	})
	found: [dynamic]Smaller_Value
	add_parts :: proc(found: ^[dynamic]Smaller_Value, whole, part: Value, is_there: Term, depth: int) {
		if depth > 3 do return
		is_there := and(is_there, not(is_nil(part))) if part.kind == .Pointer else is_there
		for field, i in part.record.fields do if field.type.record != nil && field.type.kind != .Row {
			inner := get_field(part, i)
			is_there := and(is_there, has_variant(part, i)) if part.kind == .Union else is_there
			if inner.type == whole.type do append(found, Smaller_Value{whole.type, whole.ast, inner.ast, is_there})
			else do add_parts(found, whole, inner, is_there, depth + 1)
		}
	}
	next: for constant in search.in_calls {
		value := Value{ast = constant}
		for env in ([2][]Binding{check.locals, check.env}) do for binding in env do if binding.value.ast == constant && binding.value.type != nil do value = binding.value
		if value.type == nil { // a variable of a loop that is over
			sort := sort_in(constant)
			if sort == int_sort do value.type, value.unbounded = type_int, true
			for record in verifier.records_in_order do if record.pointer_sort == sort do value.type = type_of_pointer(record)
			if value.type == nil do continue
		}
		#partial switch value.kind {
		case .Pointer, .Union: if !goes_up do add_parts(&found, value, value, true_formula, 0)
		case .Int:
			// Its own limits are a part of the path. A Zahl has none, so there it has to stay above zero.
			next := add(value.ast, int_const(1 if goes_up else -1))
			if !value.unbounded do append(&found, Smaller_Value{value.type, value.ast, next, fits_type(type_int, next)})
			else if !goes_up do append(&found, Smaller_Value{value.type, value.ast, next, less(int_const(0), value.ast)})
		}
	}
	return found[:]
}

arguments_that_change :: proc(call: ^Ast_Node) -> []string {
	names: [dynamic]string
	if is_call(call) && len(call.meanings) > 0 do for argument, i in call.children do if argument.type == .Ident {
		pred := call.meanings[0]
		for node in nodes_in(pred.body) do if uses_pred(node, pred) && !(node.children[i].type == .Ident && node.children[i].text == pred.params[i]) do add_once(&names, argument.text)
	}
	return names[:]
}

MOST_INDUCTIONS :: 3

// Everything that could get smaller, and what is most likely comes first.
ways_to_get_smaller :: proc(theorem: ^Theorem) -> []^Ast_Node {
	if theorem.lemma == nil || theorem.is_about_axioms do return nil
	ways: [dynamic]^Ast_Node
	if theorem.way != nil {
		append(&ways, theorem.way)
		return ways[:]
	}
	if theorem.lemma.decreases != nil {
		append(&ways, theorem.lemma.decreases)
		return ways[:]
	}
	found := what_gets_smaller(theorem.lemma)
	append(&ways, ..found[:min(len(found), MOST_INDUCTIONS)])
	if len(ways) == 0 {
		numbers: [dynamic]string
		for type, i in theorem.lemma.types {
			if !is_just_a_name(type) || type.name != "Nat" && type.name != "Zahl" && type.name != "int" do continue
			append(&numbers, theorem.lemma.params[i])
		}
		for first in 0..<min(len(numbers), MOST_INDUCTIONS) do append(&ways, list_of_names(theorem.lemma, slice.concatenate([][]string{numbers[first:], numbers[:first]})))
	}
	return ways[:]
}

what_gets_smaller :: proc(lemma: ^Pred) -> []^Ast_Node {
	found: [dynamic]string
	ways: [dynamic]^Ast_Node
	for node in nodes_in(lemma.body) do if is_call(node) do for pred in node.meanings do if pred.recursive && !pred.is_opaque {
		for argument, i in node.children {
			if i >= len(pred.params) || argument.type != .Ident || !slice.contains(lemma.params[:], argument.text) do continue
			goes_by := is_tree(pred, i)
			if pred.decreases != nil do goes_by = pred.decreases.children[0].type == .Ident && pred.decreases.children[0].text == pred.params[i]
			if goes_by do add_once(&found, argument.text)
		}
		if pred.decreases == nil || first(pred.decreases).type == .Ident && len(pred.decreases.children) == 1 do continue
		way := with_only_params(lemma, with_arguments(pred.decreases, pred, node.children[:])) // like len(a) - i
		is_new := way != nil && !(len(way.children) == 1 && first(way).type == .Ident && slice.contains(found[:], first(way).text))
		for known in ways do is_new &&= way != nil && text_of_node(known) != text_of_node(way)
		if is_new do append(&ways, way)
	}
	for node in nodes_in(lemma.body) do for name, i in lemma.params do if lemma.types[i].is_pointer && lemma.types[i].name == LIST && goes_through(node, name) do add_once(&found, name)
	if lemma.body.id == .Implies do for node in conjuncts_of_node(lemma.body.children[0]) do if is_call(node) && len(node.meanings) > 0 && node.meanings[0].is_set {
		append(&ways, make_node(.List, lemma.place.line, "decreases", node))
	}
	if len(found) > 1 do append(&ways, make_node(.List, lemma.place.line, "decreases", list_of_names(lemma, found[:])))
	for name in found do append(&ways, list_of_names(lemma, {name}))
	slice.stable_sort_by(ways[:], proc(a, b: ^Ast_Node) -> bool { return !has_calls_of_preds(a) && has_calls_of_preds(b) })
	return ways[:]
}

// Behind len(x), x[i], x[i:], x[:i] and {..x, a} is a pred that goes from one node of the list x to the next one.
goes_through :: proc(node: ^Ast_Node, list: string) -> bool {
	is_it :: proc(node: ^Ast_Node, list: string) -> bool { return node.type == .Ident && node.text == list }
	#partial switch node.type {
	case .Func:  return node.text == "len" && len(node.children) == 1 && is_it(first(node), list)
	case .Index: return is_it(first(node), list) && last(node).type != .Int
	case .Part:  return is_it(first(node), list)
	case .Literal: for child in node.children[:max(len(node.children) - 1, 0)] do if child.type == .Rest && is_it(first(child), list) do return true
	}
	return false
}

// For lemmas that are proved together: what they have in common is these preds, and they use each other for something smaller.
way_with :: proc(lemma: ^Pred, group: []^Pred) -> (best: ^Ast_Node) {
	if lemma.decreases != nil do return lemma.decreases
	for node in nodes_in(lemma.body) do if is_call(node) do for pred in node.meanings do if slice.contains(group, pred) {
		at := what_it_goes_into(pred)
		if at < 0 do continue
		measure := pred.decreases if pred.decreases != nil else list_of_names(pred, {pred.params[at]})
		way := with_only_params(lemma, with_arguments(measure, pred, node.children[:]))
		if way != nil && (best == nil || has_calls_of_preds(best) && !has_calls_of_preds(way)) do best = way
	}
	return
}

// mirror(t) in mirror(mirror(t)) could get smaller, but most of the time it is t. For a set it's the number of steps.
has_calls_of_preds :: proc(way: ^Ast_Node) -> bool {
	for node in nodes_in(way) do if is_call(node) do for pred in node.meanings do if pred.recursive && !pred.is_set do return true
	return false
}

// The param that has to get smaller first of all
what_it_goes_into :: proc(pred: ^Pred) -> int {
	for param, i in pred.params do if pred.decreases != nil && mentions(first(pred.decreases), param) || pred.decreases == nil && is_tree(pred, i) do return i
	return -1
}

members_with :: proc(theorem: ^Theorem) -> []^Theorem { return theorem.together if len(theorem.together) > 0 else slice.clone([]^Theorem{theorem}) }

is_tree :: proc(pred: ^Pred, at: int) -> bool {
	be_quiet()
	type, ok := named_type(pred.place, pred.types[at])
	return ok && is_inductive(type)
}

// For value(PLUS, {x, y}) that is x: PLUS is always the same, and {x, y}[0] is x. Nothing if something else is in there, like the variable of a forall.
with_only_params :: proc(lemma: ^Pred, way: ^Ast_Node) -> ^Ast_Node {
	if way == nil do return nil
	kept: [dynamic]^Ast_Node
	for part in way.children {
		part := part
		if part.type == .Index && first(part).type == .Literal && last(part).type == .Int {
			at, _ := strconv.parse_int(last(part).text)
			elements := first(part).children[:]
			if at < len(elements) && !slice.any_of_proc(elements[:at+1], proc(one: ^Ast_Node) -> bool { return one.type == .Rest }) do part = elements[at]
		}
		is_about_params := false
		for inner in nodes_in(part) do if inner.type == .Ident && !slice.any_of_proc(inner.meanings, proc(pred: ^Pred) -> bool { return pred.is_constant }) {
			if !slice.contains(lemma.params[:], inner.text) do return nil
			is_about_params = true
		}
		if is_about_params do append(&kept, part)
	}
	return make_node(.List, lemma.place.line, "decreases", ..kept[:]) if len(kept) > 0 else nil
}

list_of_names :: proc(lemma: ^Pred, names: []string) -> ^Ast_Node {
	list := make_call(lemma.place.line, "decreases", names)
	list.type = .List
	return list
}

for_all_parameters :: proc(lemma: ^Pred, body: ^Ast_Node, names: []string = nil) -> ^Ast_Node {
	all := make_node(.Forall, lemma.place.line, "forall")
	for name, i in lemma.params do if !is_given(lemma.types[i]) if names == nil else slice.contains(names, name) {
		append(&all.children, make_node(.Var, lemma.place.line, name))
		last(all).type_name = lemma.types[i]
	}
	append(&all.children, body)
	return all
}
