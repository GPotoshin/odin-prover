package main

import "core:fmt"
import "core:slice"
import "core:strings"
import "z3"

/*
If a check isn't proved at once then one attempt also knows all axioms and all lemmas from above, as if there was a 'use' for each of
them, and a lemma without a decreases gets an induction. The ones that Z3 needed are added to the calls of the theorem, so that it
is only proved if they are. All of that is only in the process of this attempt, so it can't make another one slower.
*/

Automatic_Lemma :: struct {
	name: string,
	formula, mark, triggered: Term,
}

automatic_lemmas: [dynamic]Automatic_Lemma

may_find :: proc(theorem, lemma: ^Theorem) -> bool {
	if only_lemmas != "" && !is_line_of(only_lemmas, lemma.key) do return false
	if theorem.in_clauses || lemma.has_failed || is_only_for_floats(theorem, lemma) || lemma.needs[theorem] || without_lemmas || !has_types(lemma) do return false
	return may_use_lemma(theorem, lemma)
}

// A lemma about a type that 1prover doesn't have was reported already, and nobody can use it.
has_types :: proc(theorem: ^Theorem) -> bool {
	if theorem.lemma == nil || theorem.lemma.is_polymorphic do return true
	if known, is_known := verifier.lemmas_with_types[theorem]; is_known do return known
	be_quiet()
	are_there := true
	for type in theorem.lemma.types {
		_, ok := named_type(theorem.lemma.place, type, allow_slice = true)
		are_there &&= ok
	}
	verifier.lemmas_with_types[theorem] = are_there
	return are_there
}

// With numbers 'forall x: f64' is about every real number. What is proved with the bits may be wrong for one that isn't a float.
is_only_for_floats :: proc(theorem, lemma: ^Theorem) -> bool { return lemma.is_ieee && !theorem.is_ieee }
is_used_for_other_numbers :: proc(theorem, lemma: ^Theorem) -> bool { return (theorem.found[lemma] || theorem.for_all[lemma]) && is_only_for_floats(theorem, lemma) }

// A proof must never go in circles: a lemma can only use the ones above it, and none that relies on it. For lemmas that are proved together that is
// so for all of them.
may_use_lemma :: proc(theorem, lemma: ^Theorem) -> bool {
	members := members_with(theorem)
	if slice.contains(members, lemma) do return false
	if theorem.lemma == nil do return true
	if !theorem.is_discovered || lemma.is_discovered do for other in verifier.lemma_theorems {
		if slice.contains(members, other) do break
		if other == lemma do return true
	}
	if !theorem.is_second_try && !theorem.is_discovered && len(members) == 1 || !real(lemma).is_reliable do return false
	for member in members do if relies_on(lemma, member) do return false
	return true
}

relies_on :: proc(theorem, on: ^Theorem) -> bool { return slice.contains(relied_on(theorem), real(on)) }

only_lemmas: string

is_line_of :: proc(lines, line: string) -> bool {
	lines := lines
	for one in strings.split_lines_iterator(&lines) do if one == line do return true
	return false
}

has_automatic_lemmas :: proc() -> bool {
	theorem := verifier.theorem
	for induction in verifier.inductions do if induction.by != nil do return true
	if !theorem.in_clauses do for axiom in verifier.axioms do if !is_about_procedures(axiom) do return true
	for lemma in verifier.lemma_theorems do if may_find(theorem, lemma) do return true
	return false
}

find_automatic_lemmas :: proc(check: ^Check, variant: int) {
	be_quiet()
	verifier.has_all_patterns = true
	defer verifier.has_all_patterns = false
	theorem := verifier.theorem
	add :: proc(name: string, formula: Term) {
		append(&automatic_lemmas, Automatic_Lemma{name = name, formula = formula, mark = fresh_constant("lemma", bool_sort)})
	}
	only_terms := variant == 0
	if verifier.has_sets && only_terms {
		for used in verifier.lemma_theorems do if may_find(theorem, used) do follow_steps(check, used.lemma, used.key)
		if is_following_steps do return
	}
	if only_terms && theorem.lemma == nil && len(verifier.axioms) == 0 {
		open_goal(check)
		for used in verifier.lemma_theorems do if may_find(theorem, used) do find_matches(check^, used.lemma, used.key)
		return
	}
	if only_terms {
		find_instances(check^)
		return
	}
	if !theorem.in_clauses do for axiom in verifier.axioms do if !is_about_procedures(axiom) do add_automatic_lemma(axiom, fmt.aprintf("axiom %s", axiom.name), check^)
	for used in verifier.lemma_theorems do if may_find(theorem, used) do add_automatic_lemma(used.lemma, used.key, check^)
	by := induction_of(check^).by
	if by == nil || variant == WITH_ONE_LESS do return
	scope := Scope{theorem = theorem, env = verifier.entry}
	if says, _, ok := hypothesis_of(by, &scope, false); ok do add("", says) // now with all patterns
	add_automatic_lemma :: proc(lemma: ^Pred, name: string, check: Check) {
		keep_type_names()
		if !types_for_lemma(lemma) do return
		use := make_call(lemma.place.line, lemma.name, lemma.params[:])
		if len(lemma.params) == 0 {
			scope := Scope{theorem = verifier.theorem, may_use = true}
			if says, ok := evaluate_node(use, &scope); ok do add(name, says.ast)
			return
		}
		general: [dynamic]Term
		is_found_by_terms := false
		slices, has_slices := slices_for(lemma, check)
		heaps := [3][]Binding{slice.clone(heap_in(check.locals)), heap_in(check.locals), heap_in(verifier.entry)}
		every_heap: [dynamic]Term
		for &column in heaps[0] {
			column.value.ast = fresh_constant("heap", sort_in(column.value.ast))
			append(&every_heap, column.value.ast)
		}
		is_for_all_of_them := false
		for heap, i in heaps[:3 if is_about_heap(lemma) else 1] do if !is_for_all_of_them do for env in slices do for is_open in ([2]bool{false, true}) {
			scope := Scope{theorem = verifier.theorem, env = with_ghosts(env, heap), may_use = true, closed = !is_open && !has_slices}
			verifier.has_open_patterns = is_open
			all := for_all_parameters(lemma, use)
			verifier.every_heap = every_heap[:] if i == 0 else nil
			says := evaluate_quantifier(all, last(all), &scope) or_continue
			add_once(&general, says.ast)
			is_found_by_terms ||= verifier.has_good_pattern
			is_for_all_of_them ||= is_open && i == 0
		}
		verifier.has_open_patterns = false
		if !is_found_by_terms || verifier.theorem.lemma != nil do if says := with_variables(lemma, check, is_found_by_terms); says != nil do add(name, says)
		if !is_found_by_terms && !has_slices do add_with_same_parameters(&general, lemma)
		for says in general do add(name, says)
	}
}

is_given :: proc(type: Type_Name) -> bool { return type.is_slice || type.is_procedure }

slices_for :: proc(lemma: ^Pred, check: Check) -> (ways: [][]Binding, has_slices: bool) {
	MAX_WAYS :: 8
	found: [dynamic][]Binding
	append(&found, []Binding{})
	for name, i in lemma.types do if is_given(name) {
		has_slices = true
		type, ok := named_type(lemma.place, name, allow_slice = true)
		if !ok do return nil, true
		longer: [dynamic][]Binding
		for way in found do for env, j in ([2][]Binding{verifier.entry, check.locals}) do for binding in env {
			if binding.value.type != type || len(longer) == MAX_WAYS do continue
			if before := lookup(verifier.entry, binding.name); j == 1 && before != nil && before.value.ast == binding.value.ast do continue
			append(&longer, slice.concatenate([][]Binding{way, {{name = lemma.params[i], value = binding.value}}}))
		}
		found = longer
	}
	return found[:], has_slices
}

// In 'k <= n ==> k <= f(n)' no term tells Z3 what k could be. The most useful one is often the same as another parameter: n <= f(n).
add_with_same_parameters :: proc(general: ^[dynamic]Term, lemma: ^Pred) {
	is_in_term :: proc(node: ^Ast_Node, name: string, inside: bool) -> bool {
		if node.type == .Ident && node.text == name do return inside
		inside := inside || is_call(node) || node.type == .Index || node.type == .Field
		for child in node.children do if is_in_term(child, name, inside) do return true
		return false
	}
	for name, i in lemma.params do if !is_given(lemma.types[i]) && !is_in_term(lemma.body, name, false) do for other, j in lemma.params {
		if i == j || lemma.types[i].is_pointer != lemma.types[j].is_pointer || lemma.types[i].name != lemma.types[j].name || !is_in_term(lemma.body, other, false) do continue
		names := slice.clone(lemma.params[:])
		names[i] = other
		all := for_all_parameters(lemma, make_call(lemma.place.line, lemma.name, names))
		ordered_remove(&all.children, i)
		scope := Scope{theorem = verifier.theorem, may_use = true, closed = true}
		if says, ok := evaluate_quantifier(all, last(all), &scope); ok do append(general, says.ast)
	}
}

with_variables :: proc(lemma: ^Pred, check: Check, only_numbers: bool) -> Term {
	MAX_WAYS :: 64
	Known :: struct {
		values: [dynamic]Binding,
		depths: [dynamic]int,
	}
	add_value :: proc(known: ^Known, value: Value, depth: int) {
		if value.type == nil || value.ast == nil do return
		for other in known.values do if other.value.ast == value.ast do return
		append(&known.values, Binding{name = fmt.aprintf("variable!%d", len(known.values)), value = value})
		append(&known.depths, depth)
		if value.kind == .Record && depth < 2 do for field in fields_of(value) do add_value(known, field, depth + 1)
	}
	types := make([]^Type, len(lemma.params))
	for name, i in lemma.types {
		type, ok := named_type(lemma.place, name, allow_slice = true)
		if !ok do return nil
		if only_numbers && type.kind != .Int do return nil
		types[i] = type
	}
	known: Known
	for param in verifier.entry do add_value(&known, param.value, 0)
	for binding in check.locals do add_value(&known, binding.value, 0)
	if has_node(lemma.body, .Part) do for binding in known.values[:] do if binding.value.kind == .Slice do add_value(&known, int_value(binding.value.len), 0)
	if verifier.theorem.lemma != nil do for binding in known.values[:] do if binding.value.kind == .Int && known.depths[0] == 0 {
		before := binding.value
		before.ast = sub(before.ast, int_const(1))
		add_value(&known, before, 0)
	}
	fitting := make([][dynamic]string, len(types))
	ways := 1
	for type, i in types {
		for depth in 0..=2 do if len(fitting[i]) == 0 {
			for binding, j in known.values do if known.depths[j] == depth do if _, fits := coerce(binding.value, type); fits do append(&fitting[i], binding.name)
		}
		ways *= len(fitting[i])
		if ways == 0 || ways > MAX_WAYS do return nil
	}
	all := true_formula
	scope := Scope{theorem = verifier.theorem, env = with_ghosts(known.values[:], heap_in(check.locals)), may_use = true}
	for way in 0..<ways {
		names := make([]string, len(fitting))
		rest := way
		for list, i in fitting {
			names[i] = list[rest % len(list)]
			rest /= len(list)
		}
		use := make_call(lemma.place.line, lemma.name, names)
		if says, ok := evaluate_node(use, &scope); ok do all = and(all, says.ast)
	}
	return all
}

needed_lemmas :: proc(solver: ^z3.Solver) -> string {
	needed: [dynamic]Automatic_Lemma
	core := z3.solver_get_unsat_core(z3_context, solver)
	z3.ast_vector_inc_ref(z3_context, core)
	for i in 0..<z3.ast_vector_size(z3_context, core) do for lemma in automatic_lemmas {
		if lemma.mark == z3.ast_vector_get(z3_context, core, i) do append(&needed, lemma)
	}
	return names_of_lemmas(needed[:])
}

names_of_lemmas :: proc(lemmas: []Automatic_Lemma) -> string {
	names := strings.builder_make()
	for lemma in lemmas do if lemma.name != "" {
		strings.write_string(&names, lemma.name)
		strings.write_byte(&names, '\n')
	}
	return strings.to_string(names)
}

// Whoever asks something and believes the answer has to say so here. The lemmas may not be proved yet, and if one is wrong the answer falls with it.
use_lemmas_of :: proc(state: Check_State) { if .Proved in state.flags do use_automatic_lemmas(state.lemmas) }

use_automatic_lemmas :: proc(names: string) {
	names := names
	for name in strings.split_lines_iterator(&names) do if strings.has_prefix(name, "axiom ") {
		for axiom in verifier.axioms do if axiom.name == name[len("axiom "):] && add_once(&verifier.theorem.relies_on, axiom) do verifier.theorem.found_axioms[axiom] = true
	} else do for lemma in verifier.lemma_theorems do if lemma.key == name {
		if add_once(&verifier.theorem.calls, lemma) do verifier.theorem.found[lemma] = true
	}
}
