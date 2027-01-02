package main

import "core:fmt"
import "core:slice"
import "core:strconv"
import "z3"

/*
After a[i] = x it is clear that sum(a, i) is still the same, because it only looks at the elements before i. For Z3 that would be a
proof by induction. So if everything that a recursive pred reads from an array is before one of its parameters, or not before
it, then that is a fact about it, by induction over its decreases:

	n <= i ==> sum(a[i := x], n) == sum(a, n)
*/

Frame :: struct {
	array, limit: int,
	is_before: bool,
}

// Nothing overflows if the limit is this far from the ends of int.
MOST_STEPS :: 1000

find_frames :: proc(pred: ^Pred) {
	body := with_bodies_of_preds(pred.body)
	for type, array in pred.param_types[:len(pred.params) - len(pred.columns)] do if type.kind == .Map {
		for limit_type, limit in pred.param_types do if limit_type.kind == .Int do for is_before in ([2]bool{true, false}) {
			frame := Frame{array, limit, is_before}
			if !is_frame(pred, body, frame) do continue
			append(&pred.frames, frame)
			for declaration in versions_of(pred) do append(&verifier.definitions_of_preds, says_frame(pred, frame, declaration))
		}
	}
}

says_frame :: proc(pred: ^Pred, frame: Frame, declaration: ^z3.Func_Decl) -> Term {
	variables: [dynamic]Term
	for type, i in pred.param_types do append(&variables, fresh_constant(pred.params[i], sort_of(type)))
	args := slice.clone(variables[:])
	at, element := fresh_constant("at", int_sort), fresh_constant("element", sort_of(pred.param_types[frame.array].element))
	append(&variables, at, element)
	before := apply(declaration, ..args)
	limit := args[frame.limit]
	args[frame.array] = with_element(args[frame.array], at, element)
	after := apply(declaration, ..args)
	limits := limits_of(type_int)
	is_outside := and(at_most(limit, at), less(big_number(limits.low + MOST_STEPS), limit)) if frame.is_before else and(less(at, limit), less(limit, big_number(limits.high - MOST_STEPS)))
	return for_all(variables[:], {pattern(after)}, implies(is_outside, equal(after, before)))
}

is_frame :: proc(pred: ^Pred, body: ^Ast_Node, frame: Frame) -> bool {
	Search :: struct {
		pred: ^Pred,
		using frame: Frame,
		ranges: [dynamic]^Ast_Node,
	}
	is_name :: proc(node: ^Ast_Node, name: string) -> bool {
		if is_call_of_len(node) do return length_name(first(node).text) == name
		return node.type == .Ident && node.id == .None && node.text == name
	}
	is_call_of_len :: proc(node: ^Ast_Node) -> bool { return node.type == .Func && node.text == "len" && len(node.children) == 1 && first(node).type == .Ident }
	// The length of a slice isn't in the call, see find_groups().
	argument_of :: proc(node: ^Ast_Node, pred: ^Pred, i: int) -> ^Ast_Node {
		return node.children[i] if i < len(node.children) else make_node(.Func, node.line, "len", node.children[pred.lengths[i - len(node.children)]])
	}
	// How far is it from the limit? If the limit is n: it is at most n + offset, or at least that.
	offset_of :: proc(search: ^Search, node: ^Ast_Node) -> (offset: int, ok: bool) {
		if is_name(node, search.pred.params[search.limit]) do return 0, true
		if node.type == .Ident do #reverse for variable in search.ranges do if variable.text == node.text {
			if !search.is_before do return offset_of(search, variable.children[0])
			offset = offset_of(search, variable.children[1]) or_return
			return offset if .Inclusive in variable.traversal_flags else offset - 1, true
		}
		if (node.id == .Plus || node.id == .Minus) && len(node.children) == 2 {
			if node.children[1].type != .Int do return
			step := int_literal(node.children[1].text) or_return
			amount := int(known_number(step.ast) or_return)
			if amount < 0 || amount > MOST_STEPS do return
			is_away := (node.id == .Minus) == search.is_before
			if is_away && !is_name(first(node), search.pred.params[search.limit]) do return
			offset = offset_of(search, first(node)) or_return
			return offset - amount if node.id == .Minus else offset + amount, true
		}
		return
	}
	is_good :: proc(search: ^Search, node: ^Ast_Node) -> bool {
		count := len(search.ranges)
		defer resize(&search.ranges, count)
		array, limit := search.pred.params[search.array], search.pred.params[search.limit]
		if (node.type == .Var || node.type == .Set) && (node.text == array || node.text == limit) do return false
		if node.type == .Forall || node.type == .Exists do for variable in variables_of(node) {
			for i := len(search.ranges) - 1; i >= 0; i -= 1 do if search.ranges[i].text == variable.text do return false
			if variable.type_name.name == IN_RANGE do append(&search.ranges, variable)
		}
		if node.type == .Index && is_name(first(node), array) {
			offset := offset_of(search, last(node)) or_return
			return (offset <= -1 if search.is_before else offset >= 0) && is_good(search, last(node))
		}
		if is_call(node) && len(node.meanings) == 1 {
			used := node.meanings[0]
			for argument, i in node.children {
				if !is_name(argument, array) {
					is_good(search, argument) or_return
					continue
				}
				frames := used.frames[:]
				if used == search.pred do frames = {search.frame}
				fits := false
				for frame in frames do if frame.array == i && frame.is_before == search.is_before {
					offset, is_known := offset_of(search, argument_of(node, used, frame.limit))
					if !is_known || offset > 0 && search.is_before || offset < 0 && !search.is_before do continue
					goes_by_limit := used.decreases != nil && is_name(used.decreases.children[0], used.params[frame.limit])
					fits ||= used != search.pred || offset == 0 || goes_by_limit && search.is_before || offset == 1 && !search.is_before
				}
				if !fits do return false
			}
			return true
		}
		if is_name(node, array) do return false
		if is_call_of_len(node) do return true
		for child in node.children do is_good(search, child) or_return
		return true
	}
	search := Search{pred = pred, frame = frame}
	return is_good(&search, body)
}

// No list has more nodes than fit in memory. So for the pointers in the code a pred like size(), which is at most 1 more than for the next
// node, never overflows. For what is only in a clause that would be wrong, and for a tree too: two nodes can have the same one below them.
limit_sizes :: proc() {
	is_at_most_depth :: proc(pred: ^Pred) -> bool {
		x := Value{type = pred.param_types[pred.shrinking], ast = pred.parameters[pred.shrinking]}
		depth := fresh_constant("depth", int_sort)
		smaller := at_most(int_const(0), depth)
		for term in subterms(pred.formula) do if is_app_of(term, pred.closed_declaration) do smaller = and(smaller, or(is_nil(x), less(term, depth)))
		return quick_check(and(smaller, less(depth, pred.formula)), nil, 50) == .L_FALSE
	}
	if len(verifier.real_pointers) == 0 || verifier.is_small do return
	for pred in slice.clone(verifier.preds[:]) do if pred.is_natural && pred.formula != nil && len(pred.group) == 1 && pred.decreases == nil && pred.result_type.kind == .Int {
		Pointer :: struct { using value: Value, condition: Term }
		about: [dynamic]Pointer
		for pointer in verifier.real_pointers do if pointer.type == pred.param_types[pred.shrinking] {
			append(&about, Pointer{pointer, true_formula})
			for field in fields_of(pointer) do if field.type == pointer.type do append(&about, Pointer{field, not(is_nil(pointer))})
		}
		if len(about) == 0 || !is_at_most_depth(pred) do continue
		for pointer in about do for declaration in versions_of(pred) {
			args := unknowns(pred.param_types)
			args[pred.shrinking] = pointer.ast
			size := apply(declaration, ..args)
			limit := implies(pointer.condition, at_most(size, big_number(MOST_ELEMENTS)))
			others := slice.clone_to_dynamic(args)
			ordered_remove(&others, pred.shrinking)
			append(&verifier.marks, limit if len(others) == 0 else for_all(others[:], {pattern(size)}, limit))
		}
	}
}

// What a pred adds for one element is what it is for i + 1 without what it is for i, and an induction shows if this is right: 0 <= i && i <
// n ==> sum(a[i := x], n) == sum(a, n) + x - a[i]
find_what_a_change_does :: proc(pred: ^Pred, parameters: []Term, formula: Term) {
	of :: proc(formula: Term, array, limit, new_array, new_limit: Term) -> Term {
		from, to := [2]Term{array, limit}, [2]Term{new_array, new_limit}
		return z3.substitute(z3_context, formula, 2, raw_data(&from), raw_data(&to))
	}
	call :: proc(pred: ^Pred, frame: Frame, declaration: ^z3.Func_Decl, parameters: []Term, array, limit: Term) -> Term {
		args := slice.clone(parameters)
		args[frame.array], args[frame.limit] = array, limit
		return apply(declaration, ..args)
	}
	for frame in pred.frames do if frame.is_before {
		a, n := parameters[frame.array], parameters[frame.limit]
		i, x := fresh_constant("at", int_sort), fresh_constant("element", sort_of(pred.param_types[frame.array].element))
		changed := with_element(a, i, x)
		one := int_const(1)
		limits := and(and(at_most(int_const(0), i), less(i, n)), at_most(n, big_number(limits_of(type_int).high)))
		added := sub(of(formula, a, n, changed, add(i, one)), call(pred, frame, pred.closed_declaration, parameters, changed, i))
		before := sub(of(formula, a, n, a, add(i, one)), call(pred, frame, pred.closed_declaration, parameters, a, i))
		difference := simplified(sub(added, before))
		parts: [dynamic]Term
		is_it := fresh_constant("is_it", int_sort)
		flatten(simplified(with_fewer_cases(and(limits, equal(is_it, difference)), true)), false, &parts)
		difference = nil
		for part in parts do if is_operation(part, z3.OP_EQ) && slice.contains(subterms(part), is_it) {
			difference = argument(part, 1) if argument(part, 0) == is_it else argument(part, 0)
		}
		if difference == nil || has_case(difference) && pred.param_types[frame.array].element.kind != .Bool do continue
		is_right := proc(changed, before, difference: Term) -> Term { return equal(changed, add(before, difference)) }
		less_by_one := sub(n, one)
		hypothesis := and(
			implies(less(i, less_by_one), is_right(call(pred, frame, pred.closed_declaration, parameters, changed, less_by_one), call(pred, frame, pred.closed_declaration, parameters, a, less_by_one), difference)),
			equal(call(pred, frame, pred.closed_declaration, parameters, changed, i), call(pred, frame, pred.closed_declaration, parameters, a, i)),
		)
		wrong := and(and(limits, hypothesis), not(is_right(of(formula, a, n, changed, n), formula, difference)))
		next := add(i, one)
		if quick_check(replaced(wrong, {n}, {next}), nil, 50) != .L_FALSE do continue
		if quick_check(and(less(i, less_by_one), wrong), nil, 50) != .L_FALSE do continue
		variables := slice.concatenate([][]Term{parameters, {i, x}})
		for declaration in versions_of(pred) {
			after := call(pred, frame, declaration, parameters, changed, n)
			append(&verifier.definitions_of_preds, for_all(variables, {pattern(after)}, implies(limits, is_right(after, call(pred, frame, declaration, parameters, a, n), difference))))
		}
	}
}

/*
A tree is still a tree after a write to a node that isn't in it. So every recursive set over the heap, like

	bst :: pred(x: ^Node, low, high: int) { x == nil || low < x.key && x.key < high && bst(x.left, low, x.key) && bst(x.right, x.key, high) }

has another one that says which nodes it looks at, with the conditions that it asks before that:

	visits(bst(x, low, high), n)	x != nil && (x == n || low < x.key && x.key < high && (visits(bst(x.left, low, x.key), n) || ...))

In two heaps it says the same then, unless there is a node that it looks at, and that isn't the same in both. That is an induction over the steps that
one of them needs: what it reads before a condition is the same, so the condition is, and so is everything that is read after that. And for the same
reason visits() finds the same nodes in both.

With an 'exists' in it only the nodes count that are read for a witness, so these show that it is still true, but not that it is still false:

	exists m: int :: p(x.left, m)		exists m: int :: p(x.left, m) && visits(p(x.left, m), n)

If a pred only goes on to other nodes and hands on everything else, like a list or a tree without limits, then it is also true for every node that it
looks at, with fewer steps. So none of them leads back.
*/
VISITS :: "visits"
VISITED :: "node#"

Visit_Search :: struct {
	pred, visits: ^Pred,
	node: ^Ast_Node, // the one that is asked for
	nodes: [dynamic][]^Ast_Node, // a node that it looks at, after the conditions for that
	calls: [dynamic][]^Ast_Node,
	record: ^Record, // all of them are of this kind
	walks: int, // the only parameter that isn't handed on as it is
	is_walk: bool, // and it needs all of its calls
	has_witness: bool,
	why: string, // it isn't known
}

add_visits :: proc(preds: []^Pred) {
	for pred in preds do find_visits_once(pred)
}

find_visits_once :: proc(pred: ^Pred) {
	visits := visits_of(pred)
	if visits == nil || visits.body != nil do return
	visits.failed, visits.body = true, make_node(.Ident, pred.place.line, "true") // also for a pred that it uses and that uses it
	why := find_visits(pred)
	if why != "" {
		visits.why_failed = {pred.place.line, fmt.aprintf("which nodes '%s' looks at isn't known, because %s", pred.name, why)}
		return
	}
	visits.failed = false
	append(&verifier.preds, visits)
}

// It may be asked for before anything else is known about the pred.
visits_of :: proc(pred: ^Pred) -> ^Pred {
	if pred.visits != nil || pred.body == nil || pred.decreases != nil || pred.is_opaque || pred.result.name != "bool" do return pred.visits
	position, calls_itself := -1, false // the first one with a field that is read
	for part in nodes_in(pred.body) {
		calls_itself ||= uses_pred(part, pred)
		if part.type == .Field && position < 0 do if at, is_param := slice.linear_search(pred.params[:], first(part).text); is_param && pred.types[at].is_pointer do position = at
	}
	if position < 0 || !calls_itself do return nil
	visits := new_clone(Pred{name = fmt.aprintf("%s#%s", pred.name, VISITS), place = pred.place, text = pred.text, result = pred.result})
	visits.params, visits.types = slice.clone_to_dynamic(pred.params[:]), slice.clone_to_dynamic(pred.types[:])
	append(&visits.params, VISITED)
	append(&visits.types, pred.types[position])
	pred.visits = visits
	return visits
}

find_visits :: proc(pred: ^Pred) -> (why: string) {
	s := Visit_Search{pred = pred, visits = pred.visits, node = make_node(.Ident, pred.place.line, VISITED), walks = -1, is_walk = true}
	if !is_into_heap(pred.visits, len(pred.params)) do return "its nodes don't have the tag `verif:\"heap\"`"
	type, _ := named_type(pred.place, pred.visits.types[len(pred.params)])
	s.record = type.record
	if !look(&s, pred.body, nil, true, true) do return s.why
	all := any_of(s.nodes[:], s.calls[:])
	if all == nil do return "it looks at none"
	pred.visits.body, pred.visits.only_if_true = all, s.has_witness
	for way in s.nodes do s.is_walk &&= s.walks >= 0 && first(way[len(way)-1]).text == pred.params[s.walks] && first(way[len(way)-1]).type == .Ident
	pred.visits.walks = s.walks if s.is_walk else -1
	return ""

	any_of :: proc(nodes, calls: [][]^Ast_Node, known := 0) -> (all: ^Ast_Node) {
		for list in ([2][][]^Ast_Node{nodes, calls}) do for way in list {
			one: ^Ast_Node
			for part in way[known:] do one = part if one == nil else joined(.And, one, part)
			all = one if all == nil else joined(.Or, all, one)
		}
		return
	}
	joined :: proc(id: Node_Id, a, b: ^Ast_Node) -> ^Ast_Node {
		node := make_node(.Rel, a.line, operators[id].text, a, b)
		node.id = id
		return node
	}
	// The type of something that is a parameter or a field of one
	type_in :: proc(s: ^Visit_Search, node: ^Ast_Node) -> ^Type {
		if node.type == .Ident do for name, i in s.pred.params do if name == node.text do return named_type(s.pred.place, s.pred.types[i], allow_slice = true) or_else nil
		if node.type != .Field do return nil
		owner := type_in(s, first(node))
		if heap_pointer(owner) do return heap_member({type = owner}, node.text)
		if owner != nil && owner.kind == .Record do for field in owner.record.fields do if field.name == node.text do return field.type
		return nil
	}
	with :: proc(s: ^Visit_Search, conditions: []^Ast_Node, one: ^Ast_Node, is_opposite := false) -> []^Ast_Node {
		if one.id == .And && !is_opposite do return with(s, with(s, conditions, first(one)), last(one))
		if asks_itself(s, one) do return conditions // so it looks at more than it does
		copied := copy_of_tree(one)
		return slice.concatenate([][]^Ast_Node{conditions, {opposite_of(copied) if is_opposite else copied}})
	}
	asks_itself :: proc(s: ^Visit_Search, node: ^Ast_Node) -> bool {
		for part in nodes_in(node) do if uses_pred(part, s.pred) do return true
		return false
	}
	no :: proc(s: ^Visit_Search, format: string, node: ^Ast_Node) -> (ok: bool) { s.why = fmt.aprintf(format, text_of_new_node(node)); return }
	// It has to be true if 'is_needed' and the conditions are. And if it 'helps' then it can only make the pred true, never false.
	look :: proc(s: ^Visit_Search, node: ^Ast_Node, conditions: []^Ast_Node, is_needed := false, helps := false) -> (ok: bool) {
		#partial switch node.id {
		case .And, .Or, .Implies:
			look(s, first(node), conditions, is_needed && node.id == .And, helps && node.id != .Implies) or_return
			return look(s, last(node), with(s, conditions, first(node), node.id == .Or), is_needed && (node.id == .And || !asks_itself(s, first(node))), helps)
		}
		#partial switch node.type {
		case .Exists:
			if !helps do return no(s, "'%s' isn't only there to make it true", node)
			for var in variables_of(node) do for child in var.children do look(s, child, conditions) or_return
			nodes, calls := len(s.nodes), len(s.calls)
			look(s, last(node), conditions, helps = true) or_return
			inside := any_of(s.nodes[nodes:], s.calls[calls:], len(conditions))
			resize(&s.nodes, nodes)
			resize(&s.calls, calls)
			if inside == nil do return true
			witness := copy_of_tree(node)
			witness.children[len(witness.children)-1] = joined(.And, last(witness), inside)
			append(&s.calls, slice.concatenate([][]^Ast_Node{conditions, {witness}}))
			s.has_witness, s.is_walk = true, false
			return true
		case .Forall, .Let, .Switch, .Case, .Behind, .Update, .Part: return no(s, "there is '%s' in it", node)
		case .If:
			look(s, first(node), conditions) or_return
			knows := is_needed && !asks_itself(s, first(node))
			look(s, node.children[1], with(s, conditions, first(node)), knows, helps) or_return
			return look(s, last(node), with(s, conditions, first(node), true), knows, helps)
		case .Field:
			owner := type_in(s, first(node))
			if owner == nil do return no(s, "it isn't known what '%s' is", first(node))
			look(s, first(node), conditions) or_return
			if !heap_pointer(owner) do return true
			if member := heap_member({type = owner}, node.text); owner.record != s.record || member == nil || member.kind == .Slice do return no(s, "'%s' isn't a field of the same kind of node", node)
			// Nobody knows which node the address of nil belongs to, so it has to ask for that first.
			name, is_asked := text_of_new_node(first(node)), false
			for condition in conditions do for text in ([2]string{"!(%s == nil)", "%s != nil"}) do is_asked ||= text_of_new_node(condition) == fmt.tprintf(text, name)
			if !is_asked do return no(s, "'%[0]s' could be nil where a field of it is read, so it has to be after '%[0]s != nil &&' or '%[0]s == nil ||'", first(node))
			is_it := joined(.Eq, copy_of_tree(first(node)), copy_node(s.node))
			for known in s.nodes { // it was looked at before, with fewer conditions
				is_same := len(known) <= len(conditions) + 1 && text_of_new_node(known[len(known)-1]) == text_of_new_node(is_it)
				for condition, i in known[:len(known)-1] do is_same &&= i < len(conditions) && text_of_new_node(condition) == text_of_new_node(conditions[i])
				if is_same do return true
			}
			append(&s.nodes, slice.concatenate([][]^Ast_Node{conditions, {is_it}}))
			return true
		}
		for child in node.children do look(s, child, conditions) or_return
		if !is_call(node) || len(node.meanings) == 0 && (basic_type(node.text) != nil || only_calculates(node)) do return true
		if len(node.meanings) != 1 do return no(s, "'%s' can look at fields too", node)
		used := node.meanings[0]
		if used != s.pred {
			if !reads_fields(used) do return true
			find_visits_once(used)
			if used.visits == nil || used.visits.failed do return no(s, "'%s' can look at fields too", node)
			type, _ := named_type(used.place, used.visits.types[len(used.params)])
			if type == nil || type.record != s.record do return no(s, "'%s' looks at another kind of node", node)
			if used.visits.only_if_true && !helps do return no(s, "'%s' isn't only there to make it true", node)
			s.has_witness ||= used.visits.only_if_true
			s.is_walk = false
		}
		call := make_node(.Func, node.line, used.visits.name)
		append(&call.children, ..copy_of_tree(node).children[:])
		append(&call.children, copy_node(s.node))
		call.meanings = slice.clone([]^Pred{used.visits})
		append(&s.calls, slice.concatenate([][]^Ast_Node{conditions, {call}}))
		if used != s.pred do return true
		s.is_walk &&= is_needed
		for argument, i in node.children do if argument.type != .Ident || argument.text != s.pred.params[i] {
			s.is_walk &&= (s.walks < 0 || s.walks == i) && is_into_heap(s.pred, i)
			s.walks = i
		}
		return true
	}
}

// min(int), and min(a, b) of two numbers
only_calculates :: proc(node: ^Ast_Node) -> bool { return node.text == "min" || node.text == "max" || node.text == "abs" || node.text == "clamp" }

// Does it call itself with something else there?
changes_on_the_way :: proc(pred: ^Pred, position: int) -> bool {
	for node in nodes_in(pred.body) do if uses_pred(node, pred) && (node.children[position].type != .Ident || node.children[position].text != pred.params[position]) do return true
	return false
}

// -1 if it hands on n - 1, maybe only sometimes: 'n - 1 if x.color == .Black else n'
step_to_the_next :: proc(pred: ^Pred, position: int) -> i64 {
	for node in nodes_in(pred.body) do if uses_pred(node, pred) do for part in nodes_in(node.children[position]) {
		if (part.id != .Plus && part.id != .Minus) || len(part.children) != 2 || first(part).text != pred.params[position] || last(part).type != .Int do continue
		if step, is_small := strconv.parse_i64(last(part).text); is_small && step < 1000 do return step if part.id == .Plus else -step
	}
	return 0
}

reads_fields :: proc(pred: ^Pred) -> bool {
	used: [dynamic]^Pred
	append(&used, pred)
	for i := 0; i < len(used); i += 1 do for node in nodes_in(used[i].body) {
		if node.type == .Field || node.type == .Func && node.id == .None && len(node.meanings) == 0 && basic_type(node.text) == nil && !only_calculates(node) do return true
		for other in node.meanings do add_once(&used, other)
	}
	return false
}

// For all of its versions, because a clause is about the one that is open, and the hypothesis of an induction about another one.
same_in_both_heaps :: proc(pred: ^Pred) -> (facts, always: [dynamic]Term) {
	count := len(pred.params) - len(pred.columns)
	args := make([]Term, len(pred.params))
	for type, i in pred.param_types do args[i] = fresh_constant(pred.params[i], sort_of(type))
	other := slice.clone(args)
	for &arg, i in other[count:] do arg = fresh_constant(pred.params[count + i], sort_in(arg))
	variables := slice.concatenate([][]Term{args, other[count:]})
	sorts := make([]^z3.Sort, len(variables))
	for variable, i in variables do sorts[i] = sort_in(variable)
	node := apply(function(fmt.tprintf("%s!differs", name_for_z3(pred)), sorts, int_sort), ..variables)
	is_changed := false_formula
	for i in count..<len(args) do is_changed = or(is_changed, not(equal(element_at(args[i], node), element_at(other[i], node))))
	pointer := make_struct(pred.visits.param_types[count], {{type = type_zahl, ast = node}})
	seen := slice.concatenate([][]Term{args[:count], {pointer.ast}})
	columns: [dynamic]int
	for name in pred.visits.columns {
		at, is_there := slice.linear_search(pred.columns[:], name)
		if !is_there do return
		append(&columns, at)
		seen = slice.concatenate([][]Term{seen, {args[count + at]}})
	}
	visits := pred.visits.closed_declaration
	differs := and(apply(visits, ..seen), is_changed)
	steps :: proc(pred: ^Pred, args: []Term) -> Term { return apply(pred.steps, ..args) }
	before, later := apply(pred.closed_declaration, ..args), apply(pred.closed_declaration, ..other)
	if pred.visits.only_if_true {
		append(&facts, for_all(variables, {pattern(before, later)}, implies(before, or(later, differs))))
		for i in count..<len(args) {
			at, value := fresh_constant("at", int_sort), fresh_constant("value", sort_in(element_at(args[i], node)))
			written := slice.clone(args)
			written[i] = z3.mk_store(z3_context, args[i], at, value)
			seen[count] = make_struct(pred.visits.param_types[count], {{type = type_zahl, ast = at}}).ast
			after := apply(pred.closed_declaration, ..written)
			append(&facts, for_all(slice.concatenate([][]Term{args, {at, value}}), {pattern(after)}, implies(before, or(after, apply(visits, ..seen)))))
		}
		return
	}
	append(&facts, for_all(variables, {pattern(before, later), pattern(steps(pred, args), steps(pred, other))}, or(and(equal(before, later), equal(steps(pred, args), steps(pred, other))), differs)))
	one := fresh_constant("node", sort_in(pointer.ast))
	all := slice.concatenate([][]Term{variables, {one}})
	in_heap :: proc(seen, heap: []Term, one: Term, count: int, columns: []int) -> []Term {
		found := slice.clone(seen)
		found[count] = one
		for at, i in columns do found[count + 1 + i] = heap[count + at]
		return found
	}
	is_visited, visited_later := apply(visits, ..in_heap(seen, args, one, count, columns[:])), apply(visits, ..in_heap(seen, other, one, count, columns[:]))
	asked := pattern(is_visited, visited_later) if have_all({is_visited, visited_later}, all) else pattern(is_visited, visited_later, before, later) // it can look at fewer columns
	append(&facts, for_all(all, {asked}, or(equal(is_visited, visited_later), differs)))
	// After a write the heap from before is a part of the new one, so nobody has to ask for both.
	for i in count..<len(args) {
		at, value := fresh_constant("at", int_sort), fresh_constant("value", sort_in(element_at(args[i], node)))
		written := slice.clone(args)
		written[i] = z3.mk_store(z3_context, args[i], at, value)
		place := make_struct(pred.visits.param_types[count], {{type = type_zahl, ast = at}})
		is_hit := apply(visits, ..in_heap(seen, args, place.ast, count, columns[:]))
		names := slice.concatenate([][]Term{args, {at, value, one}})
		after := apply(pred.closed_declaration, ..written)
		append(&facts, for_all(names[:len(names) - 1], {pattern(after), pattern(steps(pred, written))}, or(and(equal(after, before), equal(steps(pred, written), steps(pred, args))), is_hit)))
		if !slice.contains(columns[:], i - count) do continue
		after = apply(visits, ..in_heap(seen, written, one, count, columns[:]))
		used: [dynamic]Term // visits() has fewer columns
		for name in names do if contains(after, name) do append(&used, name)
		append(&facts, for_all(used[:], {pattern(after)}, or(equal(after, is_visited), is_hit)))
	}
	if walks := pred.visits.walks; walks >= 0 {
		there := slice.clone(args)
		there[walks] = one
		is_in := apply(pred.closed_declaration, ..args)
		fewer := or(equal(one, args[walks]), less(apply(pred.steps, ..there), apply(pred.steps, ..args)))
		append(&always, for_all(slice.concatenate([][]Term{args, {one}}), {pattern(is_visited, is_in)}, implies(and(is_visited, is_in), and(apply(pred.closed_declaration, ..there), fewer))))
	}
	return
}

// The same for the two or three heaps that are in a question. For all pairs of heaps it would also be about the ones between two writes, and these are
// most of them. With an 'exists' in a pred Z3 only finds the witness if something about the new heap is there, so what is true goes from the older ones
// to the newer ones.
same_in_these_heaps :: proc(heaps: Heaps) -> (facts: [dynamic]Term) {
	pred := heaps.pred
	visits := pred.visits
	count := len(pred.params) - len(pred.columns)
	variables := make([]Term, count)
	for type, i in pred.param_types[:count] do variables[i] = fresh_constant(pred.params[i], sort_of(type))
	one := fresh_constant("node", sort_of(visits.param_types[count]))
	for from, i in heaps.all do for to, j in heaps.all do if heaps.ages[i] < heaps.ages[j] {
		before, after := slice.concatenate([][]Term{variables, from}), slice.concatenate([][]Term{variables, to})
		is_before, is_after := apply(pred.closed_declaration, ..before), apply(pred.closed_declaration, ..after)
		patterns := []^z3.Pattern{pattern(is_before), pattern(is_after)}
		differs := looks_at_a_change(pred, before, to)
		if visits.only_if_true {
			append(&facts, for_all(variables, patterns, implies(is_before, or(is_after, differs))))
			continue
		}
		append(&facts, for_all(variables, patterns, or(and(equal(is_before, is_after), equal(apply(pred.steps, ..before), apply(pred.steps, ..after))), differs)))
		seen, seen_later := apply(visits.closed_declaration, ..with_visited(pred, before, one)), apply(visits.closed_declaration, ..with_visited(pred, after, one))
		append(&facts, for_all(slice.concatenate([][]Term{variables, {one}}), {pattern(seen), pattern(seen_later)}, or(equal(seen, seen_later), differs)))
	}
	return
}

// The arguments of visits(...), which only has the columns that it needs
with_visited :: proc(pred: ^Pred, args: []Term, node: Term) -> []Term {
	count := len(pred.params) - len(pred.columns)
	seen := slice.concatenate([][]Term{args[:count], {node}})
	for name in pred.visits.columns do if at, is_there := slice.linear_search(pred.columns[:], name); is_there do seen = slice.concatenate([][]Term{seen, {args[count + at]}})
	return seen
}

// What is made later has a higher number. If that is wrong then it's only not as quick.
age_of :: proc(heap: []Term) -> (age: u32) {
	for column in heap do age = max(age, z3.get_ast_id(z3_context, column))
	return
}

// 'args' with the columns of one heap, and the columns of another one
looks_at_a_change :: proc(pred: ^Pred, args, other: []Term) -> (differs: Term) {
	count := len(args) - len(other)
	all := slice.concatenate([][]Term{args, other})
	sorts := make([]^z3.Sort, len(all))
	for a, i in all do sorts[i] = sort_in(a)
	node := apply(function(fmt.tprintf("%s!differs", name_for_z3(pred)), sorts, int_sort), ..all)
	is_changed := false_formula
	for column, i in other do is_changed = or(is_changed, not(equal(element_at(args[count + i], node), element_at(column, node))))
	return and(apply(pred.visits.closed_declaration, ..with_visited(pred, args, make_struct(pred.visits.param_types[count], {{type = type_zahl, ast = node}}).ast)), is_changed)
}
