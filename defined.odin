package main

import "core:fmt"
import "core:slice"
import "core:strings"
import "core:time"
import "z3"

/*
WHAT THE OPERATIONS IN A CLAUSE NEED

For Z3 an array goes on behind its end, so 'a[len(a)] == a[len(a)]' is true. In Odin there is nothing to read, and whoever writes it in a clause
didn't mean that. So after the proof there is one more question about every clause: is each index inside of its array, is nothing divided by 0,
and is no pointer nil? What stands around it counts: 'len(a) > 0 ==> a[0] == 42' is right for an empty a too.

An invariant is no promise, it only helps the proof. If it says something about a[k] behind the end then that is true or false for Z3 as for
everything else, and what is proved with it stays right. So there it is only worth a note, and nobody has to write one more clause.

The same question is asked where a number of the code meets a 'Zahl'. 'a + 1' is what Odin calculates for a u8, so 'a + 1 == Zahl(256)' would compare
256 with 0, and nobody would see why. So there the sum has to fit into its type, or the clause has to say what it means: 'Zahl(a) + 1' never
overflows, 'Zahl(a + 1)' does what Odin does. This is also asked about lemmas.

It is asked last, so everything that is proved can be used, and no proof is disturbed. In preds, lemmas and axioms an array is endless, as in
mathematics: a definition is allowed to say something about a[i] and leave it to others when that is useful.
*/

Clause_Use :: struct {
	type:  Clause_Type,
	clauses: []Clause,
	scope: Scope,
	line:  int,
}

Search_For_Needs :: struct {
	facts:  [dynamic]Term, // what is known at this place in the clause
	clause: Clause,
	line:   int,
	is_guidance: bool,
	is_lemma: bool, // there only the numbers count
}

note_use :: proc(type: Clause_Type, clauses: []Clause, scope: Scope, line: int) {
	theorem := verifier.theorem
	if theorem.lit == nil && theorem.lemma == nil || scope.theorem != theorem || verifier.defining != nil || verifier.inlining > 0 || verifier.is_small || len(verifier.heap_columns) > 0 do return
	needs_something :: proc(clause: Clause) -> bool { return can_be_undefined(clause.prop) }
	if !slice.any_of_proc(clauses, needs_something) do return
	scope := scope
	scope.env, scope.bound = slice.clone(scope.env), {}
	append(&verifier.clause_uses, Clause_Use{type, clauses, scope, line})
}

can_be_undefined :: proc(node: ^Ast_Node) -> bool {
	for part in nodes_in(node) do if divides(part) || can_overflow(part) do return true
	else do #partial switch part.type {
	case .Index, .Part, .Behind, .Variant, .Field: return true
	case .Func:
		if procedure_in_clause(part.text) != nil do return true
		for pred in part.meanings do if pred.requires != nil do return true
	}
	return false
}

divides :: proc(node: ^Ast_Node) -> bool { return node.id == .Divide || node.id == .Modulo || node.id == .Mod_Floor }

// Is every clause about something that has a value? What it is about may only follow from a guess that no proof has needed.
// Is it only about what the procedure got? After a loop or a call it can be unknown because something else isn't proved.
is_about_beginning :: proc(check: Check) -> bool {
	given: [dynamic]Term
	for param in verifier.entry do for term in ([2]Term{param.value.ast, param.value.len}) do if term != nil do append(&given, ..constants_around(term, {}))
	return len(constants_around(and(check.path, check.condition), given[:])) == 0
}

// If the proof has failed, then a clause without a value can be the reason.
clauses_are_defined :: proc(states: []Check_State, work: ^time.Duration, has_failed := false) -> bool {
	if len(verifier.clause_uses) == 0 do return true
	checks := verifier.checks
	defer verifier.checks = checks
	needs := what_clauses_need()
	if len(needs) == 0 do return true
	found := make([]Check_State, len(needs))
	for try in 0..<2 {
		open: [dynamic]int
		for &state, i in found do if .Proved not_in state.flags {
			state = {}
			append(&open, i)
		}
		verifier.checks = needs
		decide(found, open[:], .Short, work)
		verifier.checks = checks
		are_all := true
		for state in found do are_all &&= .Proved in state.flags
		if are_all {
			for state in found do use_lemmas_of(state)
			for state, i in states do if checks[i].candidate > 0 && verifier.candidates[checks[i].candidate].is_used do use_lemmas_of(state)
			return true
		}
		is_promised := false
		for state, i in found do is_promised ||= .Proved not_in state.flags && !needs[i].is_guidance
		if !is_promised || try > 0 || has_failed || len(verifier.candidates) == 0 || !use_candidates(states, work) do break
	}
	for state, i in found do if .Proved not_in state.flags && needs[i].is_guidance {
		if options.checks do detail("%s: maybe not, but the proof doesn't rely on it: %s", place(needs[i].line), failure_of(needs[i].goal))
	}
	for state, i in found do if .Proved not_in state.flags && !needs[i].is_guidance && (!has_failed || is_about_beginning(needs[i])) {
		tell(.Not_Proved, needs[i].line, verifier.theorem.name, "%s", failure_of(needs[i].goal)).goal = needs[i].goal
		if needs[i].goal.kind == .Fits do detail("%s", needs[i].goal.whose)
		else do detail("Outside of that it has no value, so the clause has to say first when it has one: '... ==> ...'")
		return false
	}
	if !has_failed do for state in found do use_lemmas_of(state)
	return true
}

what_clauses_need :: proc() -> [dynamic]Check {
	be_quiet()
	checks := verifier.checks
	defer verifier.checks = checks
	verifier.checks = {}
	for use in verifier.clause_uses {
		scope := use.scope
		search := Search_For_Needs{line = use.line, is_guidance = use.type == .Invariant, is_lemma = verifier.theorem.lemma != nil}
		add_facts(&search.facts, scope.known)
		for clause in use.clauses do if clause.type == use.type && !clause.is_off && !says_disjoint(clause) {
			if condition, ok := evaluate_clause(clause, &scope); ok do add_facts(&search.facts, condition)
		}
		for clause in use.clauses do if clause.type == use.type && !clause.is_off && !says_disjoint(clause) {
			search.clause = clause
			find_needs(&search, clause.prop, &scope)
		}
	}
	return verifier.checks
}

add_facts :: proc(facts: ^[dynamic]Term, condition: Term) {
	if condition == nil || condition == true_formula do return
	if is_operation(condition, z3.OP_AND) do for i in 0..<argument_count(condition) do add_facts(facts, argument(condition, i))
	else do append(facts, condition)
}

// The same calculation with a Zahl in it from the start: Zahl(a) + 1, 2 * Zahl(n) - k
without_limit :: proc(node: ^Ast_Node) -> (text: string, has_one: bool) {
	if !can_overflow(node) {
		if node.type == .Int do return node.text, false
		inside := text_of_node(node)
		if strings.has_prefix(inside, "(") && strings.has_suffix(inside, ")") do inside = inside[1:len(inside)-1]
		return fmt.aprintf("Zahl(%s)", inside), true
	}
	if node.type == .If {
		a, _ := without_limit(node.children[1])
		b, _ := without_limit(node.children[2])
		return fmt.aprintf("%s if %s else %s", a, text_of_node(first(node)), b), true
	}
	in_brackets :: proc(node: ^Ast_Node, text: string, whole: ^Ast_Node, is_last: bool) -> string {
		if node.id == .None && node.type != .If do return text
		if node.id != .None && (precedence(node.id) > precedence(whole.id) || !is_last && precedence(node.id) == precedence(whole.id)) do return text
		return fmt.aprintf("(%s)", text)
	}
	if len(node.children) == 1 {
		text, has_one = without_limit(first(node))
		return fmt.aprintf("-%s", in_brackets(first(node), text, node, true)), has_one
	}
	left, right: string
	left, has_one = without_limit(first(node))
	if has_one && !can_overflow(last(node)) do right = text_of_node(last(node))
	else do right, has_one = without_limit(last(node))
	return fmt.aprintf("%s %s %s", in_brackets(first(node), left, node, false), operators[node.id].text, in_brackets(last(node), right, node, true)), true
}

find_needs :: proc(search: ^Search_For_Needs, node: ^Ast_Node, scope: ^Scope) {
	if !can_be_undefined(node) do return
	need :: proc(search: ^Search_For_Needs, condition: Term, node: ^Ast_Node, why: string, is_number := false) {
		if search.is_lemma && !is_number do return
		conditions: [dynamic]Term
		add_facts(&conditions, simplified(condition))
		whose := ""
		if is_number {
			text, _ := without_limit(node)
			whose = fmt.aprintf("'%s' never overflows, and 'Zahl(%s)' is what Odin calculates", text, text_of_node(node))
		}
		for one in conditions do if !slice.contains(search.facts[:], one) {
			path := true_formula
			for fact in search.facts do path = and(path, fact)
			for check in verifier.checks do if check.path == path && check.condition == one do return
			append(&verifier.checks, Check{path = path, condition = one, line = node.line, is_guidance = search.is_guidance, goal = {whose = whose, kind = .Fits if is_number else .Defined, clause = fmt.aprintf("'%s' in '%s' is only there if %s", text_of_node(node), search.clause.text, why) if !is_number else fmt.aprintf("'%s', calculated as %s in '%s',", text_of_node(node), why, search.clause.text)}})
		}
	}
	with_fact :: proc(search: ^Search_For_Needs, node: ^Ast_Node, scope: ^Scope, fact: Term) {
		count := len(search.facts)
		add_facts(&search.facts, fact)
		inner := scope^
		inner.known = also_known(scope, fact) if fact != nil else scope.known
		find_needs(search, node, &inner)
		resize(&search.facts, count)
	}
	// What is calculated with the numbers of the code before it meets one that has no limit
	need_to_fit :: proc(search: ^Search_For_Needs, node: ^Ast_Node, scope: ^Scope) {
		if !can_overflow(node) do return
		as_in_odin, is_there := evaluate_node(node, scope)
		if !is_there || as_in_odin.type == nil || is_exact(as_in_odin) || !is_integer_type(as_in_odin.type) do return
		if exact, ok := evaluate_exactly(node, scope); ok && exact.type != nil do need(search, fits_type(as_in_odin.type, exact.ast), node, text_of_type(as_in_odin.type), is_number = true)
	}
	truth_of :: proc(node: ^Ast_Node, scope: ^Scope) -> Term {
		value, ok := evaluate_node(node, scope)
		return value.ast if ok && value.kind == .Bool else true_formula
	}
	#partial switch node.id {
	case .And, .Implies, .Or:
		find_needs(search, first(node), scope)
		left := truth_of(first(node), scope)
		with_fact(search, last(node), scope, not(left) if node.id == .Or else left)
		return
	}
	if divides(node) {
		for child in node.children do find_needs(search, child, scope)
		by, ok := evaluate_node(last(node), scope)
		if ok && by.type != nil && (by.kind == .Int || by.kind == .Sized) do need(search, not(equal(to_zahl(by).ast, int_const(0))), node, fmt.aprintf("'%s' isn't 0", text_of_node(last(node))))
		return
	}
	#partial switch node.type {
	case .If:
		find_needs(search, first(node), scope)
		condition := truth_of(first(node), scope)
		with_fact(search, node.children[1], scope, condition)
		with_fact(search, last(node), scope, not(condition))
		return
	case .Let:
		find_needs(search, first(node), scope)
		value, ok := evaluate_node(first(node), scope)
		if !ok do return
		depth := len(scope.bound)
		append(&scope.bound, Binding{name = node.text, value = value})
		find_needs(search, last(node), scope)
		resize(&scope.bound, depth)
		return
	case .Forall, .Exists, .Function:
		depth, count := len(scope.bound), len(search.facts)
		defer { resize(&scope.bound, depth); resize(&search.facts, count) }
		for var in variables_of(node) {
			type, ends := type_int, [2]Value{}
			if var.type_name.name == IN_RANGE {
				for end in var.children do find_needs(search, end, scope)
				for &end, i in ends do end = evaluate_node(first(var) if i == 0 else last(var), scope) or_else {}
				if is_exact(ends[0]) || is_exact(ends[1]) do type = type_zahl
			} else {
				ok: bool
				if var.type_name.name == "" do type, _ = type_from_uses(var, last(node), scope)
				if var.type_name.name != "" || type == nil do type, ok = named_type(var, var.type_name)
				else do ok = true
				if !ok || type.kind == .Slice || type.kind == .Procedure do return
			}
			// It stands for all of them, because nothing else is known about it.
			value := variable_value(type, fresh_constant(var.text, sort_of(type)))
			add_facts(&search.facts, fits_type(type, value.ast))
			append(&scope.bound, Binding{name = var.text, value = value})
			for end, i in ends do if end.type != nil && (end.kind == .Int || end.kind == .Sized) { // the next range can be about it: z in a[y]..<n
				number := to_zahl(end).ast
				add_facts(&search.facts, at_most(number, value.ast) if i == 0 else at_most(value.ast, number) if .Inclusive in var.traversal_flags else less(value.ast, number))
			}
		}
		find_needs(search, last(node), scope)
		return
	case .Switch, .Case: return // a pattern knows what is in it
	case .Func:
		if node.text == "old" && len(node.children) == 1 {
			old := scope^
			old.env, old.later, old.result = scope.old, scope.env, nil
			find_needs(search, first(node), &old)
			return
		}
		if node.text == "at" && len(node.children) == 2 do return
		for child, i in node.children {
			find_needs(search, child, scope)
			wants_exact := len(node.meanings) > 0
			for user in node.meanings do wants_exact &&= is_exact_type(user.types[i])
			if wants_exact do need_to_fit(search, child, scope)
		}
		for pred in node.meanings do if pred.requires != nil && (len(node.meanings) == 1 || !pred.is_built_in) {
			env := make([]Binding, len(pred.params))
			for &binding, i in env do if i < len(node.children) do binding = {name = pred.params[i], value = evaluate_node(node.children[i], scope) or_else {}}
			for binding in env do if binding.value.type == nil do return
			there := Scope{theorem = scope.theorem, env = env, known = scope.known, pred = pred}
			if condition, ok := evaluate_node(pred.requires, &there); ok && condition.kind == .Bool do need(search, condition.ast, node, fmt.aprintf("'%s'", text_of_node(pred.requires)))
		}
		used := procedure_in_clause(node.text)
		if used == nil || len(node.meanings) > 0 || used == scope.theorem || len(used.params) != len(node.children) do return
		env := make([]Binding, len(used.params))
		for &binding, i in env do binding = {name = used.params[i].name, value = evaluate_node(node.children[i], scope) or_else {}}
		for binding in env do if binding.value.type == nil do return
		there := Scope{theorem = used, env = env, old = env, known = scope.known}
		for clause in used.spec.clauses do if clause.type == .Requires && !says_disjoint(clause) {
			if condition, ok := evaluate_clause(clause, &there); ok do need(search, condition, node, fmt.aprintf("'%s'", clause.text))
		}
		return
	}
	for child in node.children do find_needs(search, child, scope)
	if node.id != .None && len(node.children) == 2 do for child, i in node.children {
		if other, ok := evaluate_node(node.children[1-i], scope); ok && is_exact(other) do need_to_fit(search, child, scope)
	}
	#partial switch node.type {
	case .Index, .Part:
		whole, ok := evaluate_node(first(node), scope)
		if !ok || whole.type == nil || is_map(whole) || whole.kind == .Map || whole.is_loose do return
		whole = with_its_length(whole, first(node), scope)
		length := int_const(i64(whole.length)) if whole.kind == .Array else length_of(whole) if whole.kind == .Slice || whole.kind == .String else nil
		if length == nil || whole.kind == .Array && whole.type.enumeration != nil do return
		number_of :: proc(node: ^Ast_Node, scope: ^Scope, otherwise: Term) -> Term {
			if node.type == .None do return otherwise
			value, ok := evaluate_node(node, scope)
			return to_zahl(value).ast if ok && value.type != nil && (value.kind == .Int || value.kind == .Sized) else nil
		}
		if node.type == .Index {
			index := number_of(last(node), scope, nil)
			if index != nil do need(search, and(at_most(int_const(0), index), less(index, length)), node, fmt.aprintf("'%s' is in 0..<len(%s)", text_of_node(last(node)), text_of_node(first(node))))
		} else {
			low, high := number_of(node.children[1], scope, int_const(0)), number_of(node.children[2], scope, length)
			if low != nil && high != nil do need(search, and(at_most(int_const(0), low), and(at_most(low, high), at_most(high, length))), node, fmt.aprintf("both ends are in 0..=len(%s)", text_of_node(first(node))))
		}
	case .Behind, .Field:
		base, ok := evaluate_node(first(node), scope)
		if ok && base.type != nil && base.kind == .Pointer && !heap_pointer(base.type) do need(search, not(is_nil(base)), node, fmt.aprintf("'%s' isn't nil", text_of_node(first(node))))
	case .Variant:
		whole, ok := evaluate_node(first(node), scope)
		type, is_type := named_type(node, node.type_name)
		if ok && is_type && whole.kind == .Union do if i := variant_of(whole.type, type); i >= 0 do need(search, apply(whole.record.testers[i], whole.ast), node, "it is of that type")
	}
}
