package main

import "core:fmt"
import "core:slice"
import "z3"

/*
With an axiom like f(f(n)) < f(n + 1) Z3 makes new terms from new terms and never comes to an end. So one attempt has no forall about
lemmas and axioms, only what they say about the terms of the check, and then about the terms that are new in there.
*/

Known_Term :: struct {
	sort: ^z3.Sort,
	ast, length: Term,
}

own_kind: i32

add_known_term :: proc(terms: ^[dynamic]Known_Term, ast: Term, length: Term = nil) {
	if ast == nil do return
	for known in terms do if known.ast == ast do return
	append(terms, Known_Term{sort_in(ast), ast, length})
}

find_instances :: proc(check: Check, about: []Term = nil, formula: Term = nil) {
	ROUNDS :: 2
	MOST_INSTANCES_AT_ONCE :: 2000
	theorem, induction := verifier.theorem, induction_of(check).by
	Used :: struct {
		lemma: ^Pred,
		name: string,
		smaller: Smaller, // for the induction
		says, triggered: Term,
	}
	used: [dynamic]Used
	if !theorem.in_clauses do for axiom in verifier.axioms do append(&used, Used{lemma = axiom, name = fmt.aprintf("axiom %s", axiom.name), says = true_formula})
	for lemma in verifier.lemma_theorems do if may_find(theorem, lemma) do append(&used, Used{lemma = lemma.lemma, name = lemma.key, says = true_formula})
	if induction != nil {
		scope := Scope{theorem = theorem, env = verifier.entry}
		if than, ok := evaluate_measure(induction, &scope); ok do for member in members_with(theorem) {
			append(&used, Used{lemma = member.lemma, smaller = {member.way if member != theorem else induction, than}, says = true_formula})
		}
	}
	own_kind = function_kind(z3.mk_func_decl(z3_context, symbol("own"), 1, &int_sort, int_sort))
	terms: [dynamic]Known_Term
	seen: map[Term]bool
	// If there are too many then the last ones are left out, so what it is about comes first.
	if about == nil do find_terms(check.condition, &terms, &seen)
	for param in verifier.entry do add_known_term(&terms, param.value.ast, param.value.len)
	for binding in check.locals do add_known_term(&terms, binding.value.ast, binding.value.len)
	if about != nil do for term in about do add_known_term(&terms, term)
	else {
		if theorem.lemma != nil do for param in verifier.entry do if param.value.kind == .Int do add_known_term(&terms, sub(param.value.ast, int_const(1)))
		find_terms(check.path, &terms, &seen)
	}
	if formula != nil do for &one in used {
		for values in values_for_parts(one.lemma, formula) {
			instances := instances_of(one.lemma, values, 0, one.smaller, is_exact = true)
			for says in instances do one.triggered = says if one.triggered == nil else and(one.triggered, says)
		}
		if one.triggered != nil do one.says = one.triggered
	}
	first_new, ninstances := 0, 0
	search: for _ in 0..<ROUNDS {
		count := len(terms)
		for &one in used {
			for says in instances_of(one.lemma, terms[:count], first_new, one.smaller) {
				one.says = and(one.says, says)
				ninstances += 1
				if about == nil do find_terms(says, &terms, &seen)
			}
			if ninstances >= MOST_INSTANCES_AT_ONCE do break search
		}
		first_new = count
		if len(terms) == count || about != nil do break
	}
	for one in used do if one.says != true_formula do append(&automatic_lemmas, Automatic_Lemma{one.name, one.says, fresh_constant("lemma", bool_sort), one.triggered})
}

find_terms :: proc(ast: Term, terms: ^[dynamic]Known_Term, seen: ^map[Term]bool) {
	if seen[ast] || !is_application(ast) do return
	seen[ast] = true
	count := argument_count(ast)
	is_use := false
	if count > 0 {
		kind := function_kind(function_of(ast))
		is_use = kind >= own_kind - 1 || kind == z3.OP_DT_ACCESSOR // the ones that Z3 has built in are before, and the recursive ones are the last of these
	}
	for i in 0..<count {
		part := argument(ast, i)
		find_terms(part, terms, seen)
		if is_use do add_known_term(terms, part)
	}
	if is_use do add_known_term(terms, ast)
}

// value(a, n) == value(a, m) + power(m) * value(a[m:], n - m) is about every a[i:] that there is: value(b[i:], k) is what it says for a =
// b, m = i and n = k + i. Z3 only compares the terms, and k doesn't look like n - m.
values_for_parts :: proc(lemma: ^Pred, formula: Term) -> (found: [dynamic][]Known_Term) {
	MOST_WAYS :: 8
	if !has_node(lemma.body, .Part) do return
	keep_type_names()
	if !types_for_lemma(lemma) do return
	params := make([]Term, len(lemma.params))
	env := make([]Binding, len(lemma.params))
	for name, i in lemma.types {
		if name.is_procedure do return
		type, ok := named_type(lemma.place, name, allow_slice = true)
		if !ok do return
		params[i] = fresh_constant("param", sort_of(type))
		env[i] = {name = lemma.params[i], value = variable_value(type, params[i])}
		if type.kind == .Slice do env[i].value.len = big_number(MOST_ELEMENTS)
	}
	scope := Scope{theorem = verifier.theorem, env = env, closed = true}
	says, ok := evaluate_node(lemma.body, &scope)
	if !ok || says.kind != .Bool do return
	is_call_with_part :: proc(term: Term) -> bool {
		if !is_application(term) || is_open(term) do return false
		is_call := false
		for pred in verifier.preds do is_call ||= pred.recursive && function_of(term) == pred.closed_declaration
		if is_call do for part in arguments(term) do if is_part(part) do return true
		return false
	}
	calls := subterms(with_closed_calls(formula))
	for pattern in subterms(with_closed_calls(says.ast)) do if is_call_with_part(pattern) do for call in calls {
		if !is_call_with_part(call) || function_of(call) != function_of(pattern) || len(found) == MOST_WAYS do continue
		values := make([]Term, len(params))
		if !is_same_with_values(pattern, call, params, values) || slice.contains(values, nil) do continue
		terms := make([]Known_Term, len(params))
		for &term, i in terms do term = {sort_in(values[i]), values[i], big_number(MOST_ELEMENTS)}
		append(&found, terms)
	}
	return
}

is_same_with_values :: proc(pattern, term: Term, params, values: []Term) -> bool {
	if at, is_param := slice.linear_search(params, pattern); is_param {
		if values[at] == nil do values[at] = term
		return values[at] == term || sort_in(term) == int_sort && simplified(sub(values[at], term)) == int_const(0)
	}
	if pattern == term do return true
	if sort_in(pattern) != sort_in(term) do return false
	is_product := is_operation(pattern, z3.OP_MUL) && !is_number(argument(pattern, 0))
	if sort_in(pattern) == int_sort && !is_product && function_kind(function_of(pattern)) != z3.OP_UNINTERPRETED {
		rest := sub(pattern, term)
		for &value, i in values do if value != nil do rest = replaced(rest, {params[i]}, {value})
		rest = simplified(rest)
		if rest == int_const(0) do return true
		for summand in summands_of(rest) {
			is_negated := is_operation(summand, z3.OP_MUL) && argument_count(summand) == 2 && argument(summand, 0) == int_const(-1)
			at := slice.linear_search(params, argument(summand, 1) if is_negated else summand) or_continue
			values[at] = simplified(add(params[at], rest) if is_negated else sub(params[at], rest))
			for part in subterms(values[at]) do if slice.contains(params, part) do return false
			return true
		}
		return false
	}
	// What is found is always true. So x * x in the code may be the exact x * x of a lemma, and Z3 finds out if it fits.
	is_same := is_application(term) && (function_of(term) == function_of(pattern) || is_hidden_product(term) && is_hidden_product(pattern))
	if !is_same || argument_count(term) != argument_count(pattern) do return false
	for sums in ([2]bool{false, true}) do for i in 0..<argument_count(pattern) {
		is_sum := is_operation(argument(pattern, i), z3.OP_ADD) || is_operation(argument(pattern, i), z3.OP_SUB)
		if is_sum == sums && !is_same_with_values(argument(pattern, i), argument(term, i), params, values) do return false
	}
	return true
}

// What a lemma says about some values is worked out once for unknown ones with the same limits, and then these are replaced. That is much faster.
Said :: struct {
	unknown: map[Unknown]Term,
	says: map[string][2]Term, // with pred!closed, and with pred!open
}

Unknown :: struct {
	position: int,
	sort: ^z3.Sort,
	interval: Interval,
}

instances_of :: proc(lemma: ^Pred, terms: []Known_Term, first_new: int, smaller: Smaller, is_exact := false) -> []Term {
	MAX_WAYS :: 144
	found: [dynamic]Term
	keep_type_names()
	if !types_for_lemma(lemma) do return nil
	types := make([]^Type, len(lemma.params))
	fitting := make([][dynamic]int, len(lemma.params))
	for name, i in lemma.types {
		if name.is_procedure do return nil
		type, ok := named_type(lemma.place, name, allow_slice = true)
		if !ok do return nil
		types[i] = type
		sort := sort_of(type)
		for term, j in terms do if term.sort == sort && (type.kind != .Slice || term.length != nil) do append(&fitting[i], j)
		if len(fitting[i]) == 0 do return nil
	}
	for {
		ways, most := 1, 0
		for list, i in fitting {
			ways *= len(list)
			if len(list) > len(fitting[most]) do most = i
		}
		if ways <= MAX_WAYS || len(fitting) == 0 do break
		pop(&fitting[most])
	}
	said: Said
	add_instance :: proc(found: ^[dynamic]Term, said: ^Said, lemma: ^Pred, types: []^Type, values: []Known_Term, smaller: Smaller) -> bool {
		like :: proc(said: ^Said, from, to: ^[dynamic]Term, value: Value) -> Term {
			if is_number(value.ast) || value.ast == true_formula || value.ast == false_formula || is_operation(value.ast, z3.OP_DT_CONSTRUCTOR) do return value.ast
			unknown := Unknown{len(from), sort_in(value.ast), interval_of(value) if value.kind == .Int || value.kind == .Sized else ANYTHING}
			if unknown not_in said.unknown {
				said.unknown[unknown] = fresh_constant("value", unknown.sort)
				if unknown.interval != ANYTHING do verifier.intervals[said.unknown[unknown]] = unknown.interval
			}
			append(from, said.unknown[unknown])
			append(to, value.ast)
			return said.unknown[unknown]
		}
		env := make([]Binding, len(lemma.params))
		from, to: [dynamic]Term
		limits := true_formula
		for given, i in values {
			value := variable_value(types[i], given.ast)
			value.len = given.length
			limits = and(limits, is_valid(types[i], value))
			value.ast = like(said, &from, &to, value)
			if value.len != nil do value.len = like(said, &from, &to, length_value(value.len))
			env[i] = {name = lemma.params[i], value = value}
		}
		way := make([]Term, 2 * len(env))
		for binding, i in env do way[2*i], way[2*i+1] = binding.value.ast, binding.value.len
		key := string(slice.to_bytes(way))
		if key not_in said.says {
			says: [2]Term
			for closed, i in ([2]bool{true, false}) {
				scope := Scope{theorem = verifier.theorem, env = env, closed = closed}
				one, ok := evaluate_node(lemma.body, &scope)
				if !ok || one.kind != .Bool do continue
				says[i] = one.ast
				if smaller.decreases != nil do says[i] = implies(is_smaller(evaluate_measure(smaller.decreases, &scope) or_return, smaller.than), says[i])
				if len(from) > 0 do says[i] = body_of(z3.mk_forall_const(z3_context, 0, u32(len(from)), raw_data(from), 0, nil, says[i])) // Z3 replaces a bound variable much faster
			}
			said.says[key] = says
		}
		slice.reverse(to[:])
		for says in said.says[key] do if says != nil do add_once(found, implies(limits, z3.substitute_vars(z3_context, says, u32(len(to)), raw_data(to))))
		return true
	}
	if is_exact {
		add_instance(&found, &said, lemma, types, terms, smaller)
		return found[:]
	}
	values := make([]Known_Term, len(lemma.params))
	is_same_type := len(types) > 1
	for type in types do is_same_type &&= type == types[0] && type.kind != .Slice
	same := 0
	if is_same_type do for term, j in terms do if j >= first_new && term.sort == sort_of(types[0]) && same < MAX_WAYS {
		same += 1
		for &value in values do value = term
		if !add_instance(&found, &said, lemma, types, values, smaller) do return nil
	}
	position := make([]int, len(lemma.params))
	ways: for {
		is_new := first_new == 0
		for at, i in position {
			is_new ||= fitting[i][at] >= first_new
			values[i] = terms[fitting[i][at]]
		}
		if is_new && !add_instance(&found, &said, lemma, types, values, smaller) do return nil
		for i := 0; ; i += 1 {
			if i == len(position) do break ways
			position[i] += 1
			if position[i] < len(fitting[i]) do break
			position[i] = 0
		}
	}
	return found[:]
}

// What a lemma says about power(x, n) for every power(..., ...) that is in the check, and about nothing else. So that is not much, and Z3 can't
// make new terms from it again and again. If one term doesn't say what all parameters are, then another one is needed too, like
// is_swapped(a, b, p - 1, p) and inversions(b, n).
find_matches :: proc(check: Check, lemma: ^Pred, name: string, calculated: Term = nil) {
	MOST :: 40
	is_about_slices :: proc(function: ^z3.Func_Decl) -> bool { for facts in verifier.facts do if function == facts.is_swapped || function == facts.is_permutation do return true; return false }
	is_call :: proc(term: Term) -> bool {
		if !is_application(term) || argument_count(term) == 0 do return false
		for pred in verifier.preds do if pred.recursive && slice.contains(([]^z3.Func_Decl){pred.open_declaration, pred.closed_declaration}, function_of(term)) do return true
		return is_about_slices(function_of(term))
	}
	is_same :: proc(a, b: Term) -> bool {
		if is_about_slices(function_of(a)) do return function_of(a) == function_of(b)
		for pred in verifier.preds do if pred.recursive {
			versions := versions_of(pred)
			if slice.contains(versions[:], function_of(a)) && slice.contains(versions[:], function_of(b)) do return true
		}
		return false
	}
	Search :: struct { says: Term, unknowns, lengths: []Term, calls, there, found: [dynamic]Term }
	search_from :: proc(s: ^Search, values: []Term) {
		missing := 0
		for value, i in values do missing += int(value == nil && !slice.contains(s.lengths, s.unknowns[i]))
		if missing == 0 {
			// The slices without a length are as long as the others, or the lemma says nothing about them.
			for &value, i in values do if value == nil do for length, j in values do if length != nil && slice.contains(s.lengths, s.unknowns[j]) do value = length
			if !slice.contains(values, nil) do add_once(&s.found, replaced(s.says, s.unknowns, values))
			return
		}
		for call in s.calls {
			helps, is_found := false, false
			for unknown, i in s.unknowns do helps ||= values[i] == nil && !slice.contains(s.lengths, unknown) && contains(call, unknown)
			if helps do next: for term in s.there do if is_same(call, term) && len(s.found) < MOST {
				more := slice.clone(values)
				for part, i in arguments(call) do if !is_same_with_values(part, argument(term, i), s.unknowns, more) do continue next
				is_found = true
				search_from(s, more)
			}
			if is_found && missing < len(values) do return
		}
	}
	s: Search
	ok: bool
	s.says, s.unknowns, s.lengths, ok = with_unknowns(lemma)
	if !ok do return
	for term in subterms(s.says) do if is_call(term) do append(&s.calls, term)
	if calculated != nil do s.calls = the_ones_that_say_all(s.calls, s.unknowns)
	// An index like i - 1 looks like the one of the lemma when it is clear that it doesn't overflow.
	if calculated != nil {
		for term in subterms(calculated) do if is_call(term) do add_once(&s.there, term)
		for lemma in automatic_lemmas do for term in subterms(lemma.formula) do if is_call(term) do add_once(&s.there, term)
	} else do for formula in ([3]Term{check.condition, check.path, with_fewer_cases(simplified(and(check.path, not(check.condition))))}) do for term in subterms(formula) do if is_call(term) do add_once(&s.there, term)
	search_from(&s, make([]Term, len(s.unknowns)))
	if calculated != nil do for one in automatic_lemmas do if one.name == name && one.formula == all_of(s.found[:]) do return
	if len(s.found) > 0 do append(&automatic_lemmas, Automatic_Lemma{name = name, formula = all_of(s.found[:]), mark = fresh_constant("lemma", bool_sort)})
}

// One call that tells what all parameters are is enough, and one of a pred from the program is better than an x[1:], which is everywhere.
the_ones_that_say_all :: proc(calls: [dynamic]Term, unknowns: []Term) -> [dynamic]Term {
	found: [2][dynamic]Term
	next: for call in calls {
		for unknown in unknowns do if !contains(call, unknown) do continue next
		is_about_lists := false
		for pred in verifier.preds do if pred.is_built_in && pred.recursive do for declaration in versions_of(pred) do is_about_lists ||= function_of(call) == declaration
		append(&found[int(is_about_lists)], call)
	}
	return found[0] if len(found[0]) > 0 else found[1] if len(found[1]) > 0 else calls
}

with_unknowns :: proc(lemma: ^Pred) -> (says: Term, unknowns, lengths: []Term, ok: bool) {
	keep_type_names()
	types_for_lemma(lemma) or_return
	found, its_lengths: [dynamic]Term
	env := make([]Binding, len(lemma.params))
	state := State{path = true_formula}
	for param, i in lemma.params {
		if lemma.types[i].is_procedure do return
		value := fresh(&state, param, named_type(lemma.place, lemma.types[i], allow_slice = true) or_else nil)
		env[i] = {name = param, value = value}
		append(&found, value.ast)
		if value.len != nil {
			append(&found, value.len)
			append(&its_lengths, value.len)
		}
	}
	scope := Scope{theorem = verifier.theorem, env = env, may_use = true}
	value := evaluate_node(make_call(lemma.place.line, lemma.name, lemma.params[:]), &scope) or_return
	return value.ast, found[:], its_lengths[:], true
}

/*
A lemma like 'reaches(a, b) && reaches(b, c) ==> reaches(a, c)' puts two ways together. If that is to be shown for a start then everything
that is known about one part, 'forall x :: guard(x) ==> reaches(x, f(x))', is also something about the start: reaches(start, x) && guard(x) ==>
reaches(start, f(x)). So Z3 goes from the start to one place after the other. And from every one of them it can take the step that is in the
definition.
*/
Way :: struct {
	variables: []Term,
	guard, call: Term,
	is_last: bool, // the hypothesis of an induction gets to the end at once
}

// A place that depends on a condition is two places, so that their positions look like the ones that are known.
Place_In_Case :: struct { condition, call: Term }
cases_of_place :: proc(call: Term) -> (cases: [dynamic]Place_In_Case) {
	MOST :: 4
	append(&cases, Place_In_Case{true_formula, call})
	for i := 0; i < len(cases) && len(cases) < MOST; {
		condition: Term
		for part in subterms(cases[i].call) do if is_operation(part, z3.OP_ITE) && !is_open(part) do condition = argument(part, 0)
		if condition == nil {
			i += 1
			continue
		}
		one := cases[i]
		cases[i] = {and(one.condition, condition), simplified(replaced(one.call, {condition}, {true_formula}))}
		append(&cases, Place_In_Case{and(one.condition, not(condition)), simplified(replaced(one.call, {condition}, {false_formula}))})
	}
	return
}

is_following_steps: bool

follow_steps :: proc(check: ^Check, lemma: ^Pred, name: string) {
	STEP_WEIGHT :: 3 // or it goes in circles if a part could be empty
	set_of :: proc(call: Term) -> ^Pred {
		if is_application(call) do for pred in verifier.preds do if pred.steps != nil && (function_of(call) == pred.open_declaration || function_of(call) == pred.closed_declaration) do return pred
		return nil
	}
	find_ways :: proc(a: Term, set: ^Pred, variables: []Term, guard: Term, ways: ^[dynamic]Way) {
		before, after, is_implication := implication(a)
		switch {
		case is_operation(a, z3.OP_AND): for part in arguments(a) do find_ways(part, set, variables, guard, ways)
		case is_implication: find_ways(after, set, variables, and(guard, before), ways)
		case ast_kind(a) == .QUANTIFIER_AST:
			if !z3.is_quantifier_forall(z3_context, a) do return
			some := constants_for(a)
			find_ways(body_for(a, some), set, slice.concatenate([][]Term{variables, some}), guard, ways)
		case set_of(a) == set: if !contains_quantifier(guard) do append(ways, Way{variables, guard, a, false})
		}
	}
	says, unknowns, _, ok := with_unknowns(lemma)
	if !ok do return
	needed, whole := true_formula, says
	for {
		before, after := implication(whole) or_break
		needed, whole = and(needed, before), after
	}
	set := set_of(whole)
	if set == nil do return
	first, second: Term
	rest := true_formula
	for part in conjuncts(needed) do switch {
	case set_of(part) != set: rest = and(rest, part)
	case first == nil: first = part
	case second == nil: second = part
	case: return
	}
	if second == nil do return
	check.condition = opened(check.condition, &check.path, nil, true)
	ways: [dynamic]Way
	rest_of_path := true_formula
	for part in conjuncts(and(may_assume(check^), check.path)) {
		find_ways(part, set, nil, true_formula, &ways)
		says := part
		for {
			if ast_kind(says) == .QUANTIFIER_AST do says = body_of(says)
			else do _, says = implication(says) or_break
		}
		// Z3 would go on from every place with these, and not only from the ones that can be reached.
		if ast_kind(part) != .QUANTIFIER_AST || set_of(says) != set do rest_of_path = and(rest_of_path, part)
	}
	induction := induction_of(check^).by
	if from, _, ok := ends_of(first, second, whole); ok && induction != nil {
		scope := Scope{theorem = verifier.theorem, env = verifier.entry, closed = true}
		if than, ok := evaluate_measure(induction, &scope); ok do for param in verifier.entry do if param.value.type == set.param_types[from] {
			if says, ok := hypothesis_about(verifier.theorem.lemma, {induction, than}, &scope, {param.name}); ok {
				count := len(ways)
				find_ways(says, set, nil, true_formula, &ways)
				for &way in ways[count:] do way.is_last = true
			}
		}
	}
	found: [dynamic]Term
	closed :: proc(set: ^Pred, call: Term) -> Term { return apply(set.closed_declaration, ..arguments(call)) }
	for goal in conjuncts(check.condition) do if set_of(goal) == set {
		from, to: [dynamic]Term // the values of the lemma's parameters that are the same in the first part and in the whole
		for part, i in arguments(first) do if part == argument(whole, i) && slice.contains(unknowns, part) {
			append(&from, part)
			append(&to, argument(goal, i))
		}
		if rest == true_formula do for place in to do add_once(&found, one_more_step(set, first, second, whole, goal, goal, place))
		for way in ways do for is_first in ([2]bool{true, false}) {
			shape := replaced(whole if is_first else second, from[:], to[:])
			from, to := slice.clone_to_dynamic(from[:]), slice.clone_to_dynamic(to[:])
			guard := way.guard
			for part, i in arguments(shape) {
				value := argument(way.call, i)
				switch {
				case slice.contains(way.variables, value) && !slice.contains(from[:], value) && !slice.contains(unknowns, part):
					append(&from, value)
					append(&to, part)
				case slice.contains(unknowns, part) && !slice.contains(from[:], part):
					append(&from, part)
					append(&to, value)
				case: guard = and(guard, equal(part, value))
				}
			}
			with_values :: proc(a: Term, from, to: []Term) -> Term { return replaced(replaced(a, from, to), from, to) }
			before := closed(set, with_values(first, from[:], to[:]))
			after := closed(set, with_values(whole, from[:], to[:]))
			limits := with_closed_calls(simplified(with_values(guard if is_first else and(guard, rest), from[:], to[:])))
			if limits == false_formula || contains(after, before) do continue
			variables: [dynamic]Term
			for some in ([][]Term{way.variables, unknowns}) do for one in some do if contains(after, one) || contains(limits, one) || !is_first && contains(before, one) do append(&variables, one)
			formula := true_formula
			for one in cases_of_place(after) do switch {
			case way.is_last: formula = and(formula, implies(one.condition, arrives(set, one.call, goal)))
			case:
				formula = and(formula, implies(one.condition, and(one.call, arrives(set, one.call, goal))))
				if rest == true_formula do formula = and(formula, implies(one.condition, one_more_step(set, first, second, whole, one.call, goal)))
			}
			patterns: [dynamic]Term
			if !is_first do append(&patterns, before)
			// Without the calls of the guard there it would also go to places where nothing is known.
			for one in variables {
				is_there := false
				for part in patterns do is_there ||= part != before && contains(part, one)
				if !is_there do for part in subterms(limits) do if is_call_of_pred(part) && contains(part, one) && !is_open(part) {
					append(&patterns, part)
					break
				}
			}
			is_known := len(patterns) > 0 || len(variables) == 0
			for one in variables {
				is_there := false
				for part in patterns do is_there ||= contains(part, one)
				is_known &&= is_there
			}
			if !is_known do continue
			formula = implies(limits if is_first else and(before, limits), formula)
			add_once(&found, for_all(variables[:], {pattern(..patterns[:])} if len(patterns) > 0 else nil, formula, STEP_WEIGHT))
		}
	}
	if len(found) == 0 do return
	is_following_steps = true
	check.path, check.way = rest_of_path, len(verifier.inductions) // what the induction says is in these steps
	append(&automatic_lemmas, Automatic_Lemma{name = name, formula = all_of(found[:]), mark = fresh_constant("lemma", bool_sort)})
}

implication :: proc(a: Term) -> (before, after: Term, ok: bool) {
	if is_operation(a, z3.OP_IMPLIES) do return argument(a, 0), argument(a, 1), true
	if !is_operation(a, z3.OP_OR) do return
	parts := arguments(a)
	before = true_formula
	for part in parts[:len(parts)-1] do before = and(before, argument(part, 0) if is_operation(part, z3.OP_NOT) else not(part))
	return before, parts[len(parts)-1], true
}

// Z3 only compares two structs if it has a reason to, so this is one: the same fields are the same place.
arrives :: proc(set: ^Pred, call, goal: Term) -> Term {
	have_same_parts :: proc(type: ^Type, a, goal: Term) -> Term {
		if type.kind != .Record && type.kind != .Pointer || !is_application(goal) do return equal(a, goal)
		record := type.record
		if function_of(goal) != (record.make_pointer if type.kind == .Pointer else record.make) || argument_count(goal) == 0 do return equal(a, goal)
		same := not(is_nil({type = type, ast = a})) if type.kind == .Pointer else true_formula
		for getter, i in record.pointer_getters if type.kind == .Pointer else record.getters do same = and(same, have_same_parts(record.fields[i].type, apply(getter, a), argument(goal, i)))
		return same
	}
	same := true_formula
	for type, i in set.param_types do if argument(call, i) != argument(goal, i) do same = and(same, have_same_parts(type, argument(call, i), argument(goal, i)))
	return implies(same, goal)
}

// A place reaches itself without any step.
is_there_at_once :: proc(set: ^Pred, args: []Term) -> bool {
	says := replaced(set.formula, set.parameters, args)
	calls: Swaps
	for part in subterms(says) do if is_application(part) && (function_of(part) == set.open_declaration || function_of(part) == set.closed_declaration) do swap(&calls, part, false_formula)
	return simplified(swapped(says, calls)) == true_formula
}

// Which arguments are the start and the end of reaches(world, start, end)
ends_of :: proc(first, second, whole: Term) -> (from, to: int, ok: bool) {
	from, to = -1, -1
	for part, i in arguments(whole) do if part != argument(first, i) {
		if to >= 0 do return
		to = i
	}
	if to < 0 do return
	for part, i in arguments(second) do if part == argument(first, to) do from = i
	return from, to, from >= 0 && from != to
}

// If this place is reached then the one after it is too.
one_more_step :: proc(set: ^Pred, first, second, whole, call, goal: Term, place: Term = nil) -> Term {
	is_from, is_to, ok := ends_of(first, second, whole)
	if !ok || place != nil && argument(call, is_from) != place do return true_formula
	args := arguments(call)
	start := args[is_from]
	args[is_from] = args[is_to] if place == nil else place
	for inner in subterms(replaced(set.formula, set.parameters, args)) {
		if !is_application(inner) || function_of(inner) != set.open_declaration && function_of(inner) != set.closed_declaration || is_open(inner) do continue
		is_next := true
		for part, i in arguments(inner) do is_next &&= part == args[i] || i == is_from
		if !is_next do continue
		if set.next == nil { // a name for it, because it can be big
			set.next = function(fmt.tprintf("%s!next", set.name), sorts_of(set.parameters), sort_in(start))
			for general in subterms(set.formula) do if is_application(general) && function_of(general) == function_of(inner) && !is_open(general) {
				after := apply(set.next, ..set.parameters)
				append(&verifier.definitions_of_preds, for_all(set.parameters, {pattern(after)}, equal(after, argument(general, is_from))))
				break
			}
		}
		next := apply(set.next, ..args)
		args[is_to] = next
		step := replaced(replaced(set.formula, set.parameters, args), {argument(inner, is_from)}, {next})
		args[is_from] = next
		if is_there_at_once(set, args) do step = replaced(step, {apply(set.closed_declaration, ..args), apply(set.open_declaration, ..args)}, {true_formula, true_formula})
		args[is_from] = start
		after := apply(set.closed_declaration, ..args)
		return implies(simplified(step), and(after, arrives(set, after, goal)))
	}
	return true_formula
}

Stride :: struct {
	forall: Term,
	step: i64,
}

// If something is known for a[3 * i] and a[3 * i + 1] and a[3 * i + 2] then the i for a[k] is k / 3.
strides_in :: proc(parts: []Term) -> []Stride {
	found: [dynamic]Stride
	for part in parts do if is_forall(part) && z3.get_quantifier_num_bound(z3_context, part) == 1 {
		for read in subterms(body_of(part)) do if is_operation(read, z3.OP_SELECT) && is_application(argument(read, 1)) do for product in subterms(argument(read, 1)) {
			if !is_operation(product, z3.OP_MUL) || argument_count(product) != 2 || ast_kind(argument(product, 1)) != .VAR_AST do continue
			if step, is_known := known_number(argument(product, 0)); is_known && step > 1 do add_once(&found, Stride{part, step})
		}
	}
	return found[:]
}

count_of :: proc(quantifier: Term) -> int { return int(z3.get_quantifier_num_bound(z3_context, quantifier)) }

is_about_numbers :: proc(a: Term) -> bool {
	if !is_forall(a) do return false
	for i in 0..<count_of(a) do if z3.get_quantifier_bound_sort(z3_context, a, u32(i)) != int_sort do return false
	return true
}

body_for :: proc(forall: Term, values: []Term) -> Term { // the last variable has the number 0
	backwards := slice.clone(values)
	slice.reverse(backwards)
	return z3.substitute_vars(z3_context, body_of(forall), u32(len(values)), raw_data(backwards))
}

terms_of_pattern :: proc(quantifier: Term, i: u32, names: []Term) -> []Term {
	pattern := z3.get_quantifier_pattern_ast(z3_context, quantifier, i)
	terms, backwards := make([]Term, z3.get_pattern_num_terms(z3_context, pattern)), slice.clone(names)
	slice.reverse(backwards)
	for &term, j in terms do term = z3.substitute_vars(z3_context, z3.get_pattern(z3_context, pattern, u32(j)), u32(len(backwards)), raw_data(backwards))
	return terms
}

constants_for :: proc(quantifier: Term) -> []Term {
	values := make([]Term, count_of(quantifier))
	for &value, i in values do value = fresh_constant("some", z3.get_quantifier_bound_sort(z3_context, quantifier, u32(i)))
	return values
}

/*
A pred with a forall about nodes in it is often used for all k. Z3 would only look inside for a k that it has found with something else, so it is
said for all k and all t at once:

	forall k :: p(k) && forall t: ^Tree :: q(k, t)		(forall k :: p(k)) && (forall k, t :: q(k, t))
*/
with_flat_quantifiers :: proc(a: Term) -> Term {
	if !contains_quantifier(a) do return a
	is_nested :: proc(a: Term) -> bool { return is_forall(a) && contains_quantifier(body_of(a)) }
	is_any := false
	for part in subterms(a) do is_any ||= is_nested(part)
	if !is_any do return a
	return with_new_parts(a, true, new(int), proc(_: ^int, a: Term, is_true: bool) -> (new: Term, is_done: bool) {
		if !is_nested(a) do return a, false
		return flat_quantifier(a), true
	})
}

flat_quantifier :: proc(a: Term, depth := 0) -> Term {
	if !contains_quantifier(body_of(a)) || depth == 3 do return a
	names := constants_for(a)
	before, after := true_formula, body_for(a, names)
	for {
		condition, inner := implication(after) or_break
		before, after = and(before, condition), inner
	}
	rest, inside := true_formula, make([dynamic]Term)
	for part in conjuncts(after) {
		if is_forall(part) && is_about_nodes(z3.get_quantifier_bound_sort(z3_context, part, 0)) do append(&inside, part)
		else do rest = and(rest, part)
	}
	if len(inside) == 0 do return a
	outer: [dynamic]^z3.Pattern
	for i in 0..<z3.get_quantifier_num_patterns(z3_context, a) do append(&outer, pattern(..terms_of_pattern(a, i, names)))
	result := for_all(names, outer[:], implies(before, rest), 1)
	for quantifier in inside {
		all := slice.concatenate([][]Term{names, constants_for(quantifier)})
		its_names := all[len(names):]
		patterns: [dynamic]^z3.Pattern
		for i in 0..<z3.get_quantifier_num_patterns(z3_context, quantifier) {
			terms, has_all := terms_of_pattern(quantifier, i, its_names), true
			for name in all {
				is_there := false
				for term in terms do is_there ||= contains(term, name)
				has_all &&= is_there
			}
			if has_all do append(&patterns, pattern(..terms))
		}
		if len(patterns) == 0 do return a
		result = and(result, flat_quantifier(for_all(all, patterns[:], implies(before, body_for(quantifier, its_names)), 1), depth + 1))
	}
	return result
}

opened :: proc(a: Term, path: ^Term, known: []Term, has_all_types := false) -> Term {
	before, after, is_implication := implication(a)
	switch {
	case is_operation(a, z3.OP_AND):
		all := true_formula
		for part in arguments(a) do all = and(all, opened(part, path, known))
		return all
	case has_all_types && is_implication: // it is all there is to show, so that can be with what is known
		path^ = and(path^, before)
		return opened(after, path, known, true)
	case is_operation(a, z3.OP_IMPLIES): return implies(before, opened(after, path, known))
	case !is_about_numbers(a) && !(has_all_types && is_forall(a)): return a
	}
	values := constants_for(a)
	if len(values) == 1 && len(known) > 0 do for forall in known do for step in i64(-1)..=1 do path^ = and(path^, body_for(forall, {add(values[0], int_const(step))}))
	return opened(body_for(a, values), path, known, has_all_types)
}

// To prove 'forall k :: p(k)' is to prove p for a k that nothing is known about, and then the lemmas can be used for this k. What is known for
// every k is probably needed for this one or for the ones next to it: power(x, k) * (x * y) is power(x, k + 1) * y.
open_goal :: proc(check: ^Check) {
	MOST :: 6
	known: [dynamic]Term
	for part in conjuncts(check.path) do if is_about_numbers(part) && count_of(part) == 1 && len(known) < MOST do append(&known, part)
	check.condition = opened(check.condition, &check.path, known[:])
}

is_hidden_product :: proc(a: Term) -> bool {
	if !is_application(a) || argument_count(a) != 2 do return false
	return function_of(a) == function(PRODUCT, {int_sort, int_sort}, int_sort) || function_of(a) == function(WRAPPED_PRODUCT, {int_sort, int_sort}, int_sort)
}

two_factors :: proc(a: Term) -> []Term {
	return arguments(a) if (is_operation(a, z3.OP_MUL) || is_hidden_product(a)) && sort_in(a) == int_sort && argument_count(a) == 2 else nil
}

// For a question like has_factor(m, n) what is multiplied somewhere is worth a try as well.
factors_as_numbers :: proc(formula: Term) -> (marks: [dynamic]Term) {
	MOST :: 12
	if verifier.number_decl == nil do return
	for part in subterms(formula) do if !is_open(part) do for factor in two_factors(part) do if !is_number(factor) && len(marks) < MOST do add_once(&marks, apply(verifier.number_decl, factor))
	return
}

// An invariant that is known often comes from the same clause as the forall to prove, and is needed for the same values. Z3 doesn't always
// see that, because it writes a[y * 100 + x] in its own way. So every forall that is known is used for these values, if they are numbers.
with_same_values :: proc(formula: Term) -> Term {
	if !contains_quantifier(formula) do return formula
	MOST :: 12
	reads_at_a_sum :: proc(forall: Term) -> bool {
		for part in subterms(body_of(forall)) do if is_operation(part, z3.OP_SELECT) {
			index := argument(part, 1)
			if is_application(index) do for inside in subterms(index) do if ast_kind(inside) == .VAR_AST do return true
		}
		return false
	}
	counts_nodes :: proc(forall: Term) -> bool {
		if count_of(forall) == 1 do for part in subterms(body_of(forall)) do if is_call_of_pred(part) && argument_count(part) == 2 {
			if ast_kind(argument(part, 1)) == .VAR_AST && sort_in(argument(part, 0)) != int_sort do return true
		}
		return false
	}
	is_goal :: proc(part: Term) -> bool {
		return is_operation(part, z3.OP_NOT) && is_about_numbers(argument(part, 0)) && (reads_at_a_sum(argument(part, 0)) || counts_nodes(argument(part, 0)))
	}
	parts := conjuncts(formula)
	strides := strides_in(parts[:])
	for part in parts do if is_operation(part, z3.OP_NOT) && len(strides_in({argument(part, 0)})) > 0 do strides = {}
	if len(strides) == 0 && !slice.any_of_proc(parts[:], is_goal) do return formula // and nothing new is made, because even that can change how long Z3 takes
	result := true_formula
	goals: [dynamic][]Term
	for part in parts {
		if !is_goal(part) && (len(strides) == 0 || !is_operation(part, z3.OP_NOT) || !is_about_numbers(argument(part, 0))) {
			result = and(result, part)
			continue
		}
		goal := argument(part, 0)
		values := make([]Term, count_of(goal))
		for &value in values do value = fresh_constant("some", int_sort)
		append(&goals, values)
		result = and(result, not(body_for(goal, values)))
	}
	if len(strides) > 0 {
		places := slice.clone_to_dynamic(verifier.strings.places[:])
		for values in goals do append(&places, ..values)
		for goal in conjuncts(result) do if is_operation(goal, z3.OP_NOT) do for part in subterms(goal) do if is_operation(part, z3.OP_SELECT) && sort_in(argument(part, 1)) == int_sort && !is_number(argument(part, 1)) && !is_open(argument(part, 1)) do add_once(&places, argument(part, 1))
		for stride in strides do for place in places[:min(len(places), MOST)] do result = and(result, body_for(stride.forall, {z3.mk_div(z3_context, place, int_const(stride.step))}))
	}
	used := 0
	for values in goals do for part in parts {
		if !is_about_numbers(part) || count_of(part) != len(values) || used == MOST do continue
		result = and(result, body_for(part, values))
		if counts_nodes(part) do for other in ([]Term{int_const(0), sub(values[0], int_const(1)), add(values[0], int_const(1))}) do result = and(result, body_for(part, {other}))
		used += 1
	}
	return result
}

Heaps :: struct {
	pred: ^Pred,
	all: [dynamic][]Term, // in the order of the columns of the pred
	ages: [dynamic]u32,
}
Facts_About_Heaps :: struct { pred: ^Pred, facts: []Term }

// The parts of a formula, also inside of its quantifiers, and the quantifiers that aren't inside of another one
parts_and_questions :: proc(formula: Term) -> (parts, questions: [dynamic]Term) {
	look_at :: proc(part: Term, parts, questions: ^[dynamic]Term, seen: ^map[Term]bool, is_inside := false) {
		if seen[part] do return
		seen[part] = true
		append(parts, part)
		if is_forall(part) && !is_inside do append(questions, part)
		if ast_kind(part) == .QUANTIFIER_AST do look_at(body_of(part), parts, questions, seen, true)
		else if is_application(part) do for other in arguments(part) do look_at(other, parts, questions, seen, is_inside)
	}
	seen: map[Term]bool
	look_at(formula, &parts, &questions, &seen)
	return
}

// What a pred over nodes is asked about, if it's in there
heaps_of :: proc(found: []Heaps, term: Term) -> (heaps: ^Heaps, its: []Term) {
	if !is_application(term) do return
	for &one in found do if its := function_of(term); its == one.pred.closed_declaration || its == one.pred.open_declaration || its == one.pred.declaration {
		all := arguments(term)
		return &one, all[len(all) - len(one.pred.columns):]
	}
	return
}

// The heaps that a question is about. A pred that another one uses is asked about the same ones.
find_heaps :: proc(parts: []Term) -> (found: [dynamic]Heaps, names: Term) {
	names = true_formula
	for pred in verifier.preds do if pred.is_set && pred.declaration != nil && !pred.failed && len(pred.columns) > 0 do append(&found, Heaps{pred = pred})
	if len(found) == 0 do return
	for part in parts do if heaps, its := heaps_of(found[:], part); heaps != nil && !slice.any_of_proc(its, is_open) {
		is_new := true
		for other in heaps.all do is_new &&= !slice.equal(other, its)
		if is_new do append(&heaps.all, slice.clone(its))
	}
	// By the names of the columns
	for &heaps in found do for &other in found do if other.pred != heaps.pred do for its in other.all {
		mine := make([]Term, len(heaps.pred.columns))
		has_all := true
		for name, i in heaps.pred.columns {
			at, is_there := slice.linear_search(other.pred.columns[:], name)
			if is_there do mine[i] = its[at]
			else do has_all = false
		}
		if !has_all do continue
		is_new := true
		for known in heaps.all do is_new &&= !slice.equal(known, mine)
		if is_new do append(&heaps.all, mine)
	}
	// After an 'if' there is one in the heap too, and that can't be in a pattern. So it gets a name.
	name_of: map[Term]Term
	for &heaps in found do for heap in heaps.all {
		append(&heaps.ages, age_of(heap))
		for &column in heap do if !allowed_in_pattern(column) {
			if column not_in name_of {
				name_of[column] = fresh_constant("heap", sort_in(column))
				names = and(names, equal(name_of[column], column))
			}
			column = name_of[column]
		}
	}
	return
}

have_all :: proc(terms, variables: []Term) -> bool {
	for variable in variables {
		is_there := false
		for term in terms do is_there ||= contains(term, variable)
		if !is_there do return false
	}
	return true
}

facts_about_heaps :: proc(found: []Heaps) -> (facts: [dynamic]Term) {
	for about in verifier.facts_about_heaps {
		is_known := false
		for heaps in found do if heaps.pred == about.pred && len(heaps.all) > 0 && len(heaps.all) <= MOST_HEAPS {
			is_known = true
			append(&facts, ..same_in_these_heaps(heaps)[:])
		}
		if !is_known do append(&facts, ..about.facts)
	}
	return
}
MOST_HEAPS :: 4

/*
After a write or a call a question is often about the new heap:

	is there a limit with bst(y, limit) now?

but all that is known is about the one from before, and mostly the answer is the same limit, maybe of another node that was at this place. So whatever
bst(_, limit) was asked about in any heap is worth a try.

If a pred hands on n - 1, like the height of a tree, then there is also the other direction: what is known about the children with n can be true for their
parent with n + 1.
*/
with_older_heaps :: proc(formula: Term, found: []Heaps, questions: []Term) -> Term {
	swaps: Swaps
	for question in questions {
		values := constants_for(question)
		all := question
		for i in 0..<z3.get_quantifier_num_patterns(z3_context, question) {
			terms := terms_of_pattern(question, i, values)
			if len(terms) != 1 do continue
			heaps, its := heaps_of(found, terms[0])
			if heaps == nil || len(heaps.all) > MOST_HEAPS do continue
			args, variables := slice.clone(arguments(terms[0])), slice.clone_to_dynamic(values)
			for &arg, j in args[:len(args) - len(its)] do if heap_pointer(heaps.pred.param_types[j]) && changes_on_the_way(heaps.pred, j) && !slice.contains(values, arg) {
				arg = fresh_constant("any", sort_in(arg))
				append(&variables, arg)
			}
			asked := arguments(terms[0])
			for arg, j in asked[:len(asked) - len(its)] do if at, is_there := slice.linear_search(values, arg); is_there && sort_in(arg) == int_sort {
				step := step_to_the_next(heaps.pred, j)
				if step == 0 do continue
				of_children: [dynamic]Term
				for part in subterms(heaps.pred.formula) do if is_application(part) && slice.contains(slice.concatenate([][]^z3.Func_Decl{{heaps.pred.open_declaration}, {heaps.pred.closed_declaration}, {heaps.pred.declaration}}), function_of(part)) && !is_open(part) {
					its := slice.clone(arguments(replaced(part, heaps.pred.parameters, asked)))
					its[j] = arg
					append(&of_children, apply(heaps.pred.closed_declaration, ..its))
				}
				if !have_all(of_children[:], values) || slice.any_of_proc(of_children[:], proc(a: Term) -> bool { return !allowed_in_pattern(a) }) do continue
				next := slice.clone(values)
				next[at] = sub(arg, int_const(step))
				all = and(all, for_all(values, {pattern(..of_children[:])}, body_for(question, next)))
			}
			for other in heaps.all {
				copy(args[len(args) - len(other):], other)
				asked := apply(heaps.pred.closed_declaration, ..args)
				if have_all({asked}, values) && allowed_in_pattern(asked) do all = and(all, for_all(variables[:], {pattern(asked)}, body_for(question, values)))
			}
		}
		if all != question do swap(&swaps, question, all)
	}
	return swapped(formula, swaps)
}
