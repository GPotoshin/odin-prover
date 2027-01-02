package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "z3"

Procedure_Fact :: struct {
	theorem: ^Theorem,
	fact: Term,
}

Waiting_Definition :: struct {
	theorem: ^Theorem,
	consts: []Term,
	body: Term,
}

Returned :: struct {
	path: Term,
	value: Value,
	env: []Binding,
	abstract: bool,
	memory: Term,
}

/*
A clause can use a procedure like a pred. For Z3 it is a function then, and this is known about it for parameters that satisfy its
requires clauses: what its ensures clauses say, and if its body has no loops and changes no slices, that it returns what the body says.

It has to be a real function, otherwise it could be a contradiction like f(x) == f(x) + 1 and prove anything. So it can't change
anything, always has to come to an end, can't rely on what is being proved, and has to be proved too.
*/

Defined_Procedures :: struct {
	facts_of_procedures: [dynamic]Procedure_Fact,
	result_limits: [dynamic]Procedure_Fact,
	defining: ^Theorem,
	waiting: [dynamic]Waiting_Definition,
	cannot_define: bool,
}

Used_In_Clauses :: struct {
	why_not: string,
	clauses_use, needs, runs: map[^Theorem]bool,
	circles: []^Pred, // for a lemma: the preds in it that use each other, and
	has_partner: bool, // is there another lemma about them?
	declaration, open_declaration, closed_declaration: ^z3.Func_Decl,
	inlined: Value,
	inlined_params, inlined_applied: []Term,
	body_is_known, is_guarded, is_short, in_clauses: bool,
}

procedure_in_clause :: proc(name: string) -> ^Theorem {
	switch name {
	case "len", "old", "at", "is_disjoint": return nil
	}
	for axiom in verifier.axioms do if axiom.name == name do return nil
	for lemma in verifier.lemmas do if lemma.name == name do return nil
	return find_procedure(name)
}

// It and no other one, or all of 'name :: proc{a, b}'
procedures_named :: proc(name: string) -> []^Theorem {
	found := make([dynamic]^Theorem, context.temp_allocator)
	if one := procedure_in_clause(name); one != nil do append(&found, one)
	else if value := find_declaration(name); value != nil do if group, is_group := value.derived_expr.(^ast.Proc_Group); is_group {
		for member in group.args do if one := procedure_in_clause(plain_name(member)); one != nil do append(&found, one)
	}
	return found[:]
}

find_procedures_in_clauses :: proc(others: []^Theorem) -> []^Theorem {
	Search :: struct {
		theorem: ^Theorem,
		seen: map[^Pred]bool,
	}
	add_node :: proc(search: ^Search, node: ^Ast_Node, in_pred: bool) {
		if node == nil do return
		if is_call(node) {
			for list, i in ([]([]^Pred){node.meanings, verifier.axioms[:], verifier.lemmas[:]}) do for pred in list do if pred.name == node.text {
				if i == 2 {
					for lemma in verifier.lemma_theorems do if lemma.lemma == pred && lemma != search.theorem do search.theorem.needs[lemma] = true
				} else if !search.seen[pred] {
					search.seen[pred] = true
					add_node(search, pred.body, true)
				}
			}
			if len(node.meanings) == 0 do for used in procedures_named(node.text) do if used != search.theorem || in_pred do search.theorem.clauses_use[used] = true
		}
		if node.type == .Ident && .Global in node.traversal_flags do if used := procedure_in_clause(node.text); used != nil { // it is a value here
			if gets_a_pointer(used.lit) do search.theorem.runs[used] = true
			else do search.theorem.clauses_use[used] = true
		}
		for child in node.children do add_node(search, child, in_pred)
	}
	add_code :: proc(theorem: ^Theorem) {
		locals := local_names(theorem.lit)
		// Parameters cover the entire body. A local declaration further down
		// need not hide an earlier reference to a procedure of the same name.
		parameters: map[string]bool
		if theorem.lit.type.params != nil do for field in theorem.lit.type.params.list do for name in field.names do parameters[plain_name(name)] = true
		labels, called: map[^ast.Ident]bool
		for node in nodes_in(theorem.lit.body) do #partial switch n in node.derived {
		case ^ast.Selector_Expr: labels[n.field] = true
		case ^ast.Implicit_Selector_Expr: labels[n.field] = true
		case ^ast.Field_Value:
			if n.field != nil do if label, ok := n.field.derived_expr.(^ast.Ident); ok do labels[label] = true
		case ^ast.Call_Expr:
			if name, is_name := strip_parens(n.expr).derived_expr.(^ast.Ident); is_name do called[name] = true
		case ^ast.Ident:
			if labels[n] || parameters[n.name] do continue
			// What an imported package declares has its name in front, so a name without one is a local variable there.
			is_local := strings.contains_rune(theorem.key, '.') && !strings.contains_rune(n.name, '.')
			if used := find_procedure(n.name); used != nil && !is_local {
				theorem.runs[used] = true
				if !called[n] && n.name not_in locals && !gets_a_pointer(used.lit) do theorem.clauses_use[used] = true // it is a value here
			}
			else if n.name == "ensure" do theorem.may_be_stopped = true
		}
	}
	// Everything that can be reached. In a large package nearly all procedures reach each other, so this has a bit for every pair.
	complete :: proc(all: []^Theorem, field: proc(theorem: ^Theorem) -> ^map[^Theorem]bool) {
		nodes, number := slice.to_dynamic(all), make(map[^Theorem]int)
		for theorem, i in all do number[theorem] = i
		for i := 0; i < len(nodes); i += 1 do for used in field(nodes[i]) do if used not_in number {
			number[used] = len(nodes)
			append(&nodes, used)
		}
		width := (len(nodes) + 63) / 64
		bits := make([]u64, width * len(nodes))
		for theorem, i in nodes do for used in field(theorem) do bits[i * width + number[used] / 64] |= 1 << uint(number[used] % 64)
		for _, through in nodes do for _, from in nodes {
			if bits[from * width + through / 64] >> uint(through % 64) & 1 == 0 do continue
			for further, i in bits[through * width:][:width] do bits[from * width + i] |= further
		}
		for theorem, i in all do for used, j in nodes do if bits[i * width + j / 64] >> uint(j % 64) & 1 != 0 do field(theorem)[used] = true
	}
	with_clauses := verifier.procs
	set_procedures(slice.concatenate([][]^Theorem{with_clauses, others}))
	everything := slice.concatenate([][]^Theorem{verifier.lemma_theorems, verifier.procs})
	for theorem in everything {
		search := Search{theorem = theorem}
		if theorem.lemma != nil {
			add_node(&search, theorem.lemma.body, false)
			add_node(&search, theorem.lemma.decreases, false)
		}
		for clause in clauses_of(theorem) do add_node(&search, clause.prop, false)
		for clause in theorem.spec.clauses do theorem.trusted ||= clause.type == .Trusted
	}
	// Most of a large package has nothing to do with the few procedures that have clauses, so only what they use is looked at.
	used := slice.to_dynamic(with_clauses)
	is_used: map[^Theorem]bool
	for theorem in with_clauses do is_used[theorem] = true
	add_used :: proc(used: ^[dynamic]^Theorem, is_used: ^map[^Theorem]bool, more: map[^Theorem]bool) {
		for one in more do if !is_used[one] {
			is_used[one] = true
			append(used, one)
		}
	}
	for theorem in everything do add_used(&used, &is_used, theorem.clauses_use)
	for i := 0; i < len(used); i += 1 {
		if used[i].lit != nil && !used[i].trusted do add_code(used[i])
		add_used(&used, &is_used, used[i].runs)
		add_used(&used, &is_used, used[i].clauses_use)
	}
	complete(verifier.procs, proc(theorem: ^Theorem) -> ^map[^Theorem]bool { return &theorem.runs })
	// One without clauses is executed wherever it is called, but that has no end if it calls itself.
	for theorem in with_clauses do for used in theorem.runs do if used.runs[used] && slice.contains(others, used) do used.in_clauses = true
	for theorem in everything {
		for used in theorem.clauses_use do theorem.needs[used] = true
		for used in theorem.runs do theorem.needs[used] = true
	}
	reached := slice.to_dynamic(slice.concatenate([][]^Theorem{verifier.lemma_theorems, with_clauses}))
	is_reached: map[^Theorem]bool
	for theorem in reached do is_reached[theorem] = true
	for i := 0; i < len(reached); i += 1 {
		add_used(&reached, &is_reached, reached[i].runs)
		add_used(&reached, &is_reached, reached[i].clauses_use)
		for used in reached[i].clauses_use {
			used.in_clauses = true
			for further in used.runs do further.in_clauses = true
		}
	}
	complete(everything, proc(theorem: ^Theorem) -> ^map[^Theorem]bool { return &theorem.needs })
	needed, helpers: [dynamic]^Theorem
	append(&needed, ..with_clauses)
	for theorem in others do append(&needed if theorem.in_clauses else &helpers, theorem)
	verifier.helpers = helpers[:]
	clear(&verifier.helpers_named)
	for helper in helpers do if helper.key not_in verifier.helpers_named do verifier.helpers_named[helper.key] = helper
	slice.sort_by(needed[:], proc(a, b: ^Theorem) -> bool { return a.lit.pos.offset < b.lit.pos.offset })
	set_procedures(needed[:])
	return needed[:]
}

is_given_away :: proc(theorem: ^Theorem, name: string) -> bool {
	if theorem.lit == nil || theorem.lit.body == nil do return false
	called: map[^ast.Expr]bool
	for call in find_all(theorem.lit.body, ^ast.Call_Expr) do called[strip_parens(call.expr)] = true
	for ident in find_all(theorem.lit.body, ^ast.Ident) do if ident.name == name && !called[ident] do return true
	return false
}

may_use_procedures :: proc(theorem: ^Theorem) -> bool {
	for used in verifier.procs do if theorem.clauses_use[used] {
		append(&theorem.calls, used)
		if used == theorem do not_verified(line_of(theorem), "its clauses use a pred that is about '%s' itself", theorem.name)
		else if used.needs[theorem] do not_verified(line_of(theorem), "its clauses can't use '%s', because that relies on '%s'", used.name, theorem.name)
		else if used.why_not != "" {
			name := fmt.tprintf("'%s'", used.name) if !strings.has_prefix(used.name, "procedure_") else fmt.tprintf("the procedure on line %d", line_in_file(line_of(used)))
			if is_given_away(theorem, used.key) do not_verified(line_of(theorem), "%s can't be a value, because %s, and whoever calls it then doesn't know that", name, used.why_not)
			else do not_verified(line_of(theorem), "its clauses can't use %s, because %s", name, used.why_not)
		}
		else do continue
		return false
	}
	return true
}

may_rely_on :: proc(theorem: ^Theorem) -> bool {
	return theorem != verifier.theorem && verifier.theorem.needs[theorem] && !theorem.needs[verifier.theorem]
}

check_procedures_in_clauses :: proc() {
	takes_procedure :: proc(param: Param) -> bool { return param.type.kind == .Procedure }
	for theorem in verifier.procs do if theorem.in_clauses {
		switch {
		case can_reach_nodes(theorem): theorem.why_not = "it can reach a node with the tag `verif:\"heap\"`"
		case !theorem.supported:       theorem.why_not = "it isn't supported"
		case theorem.spec.broken:      theorem.why_not = "some of its own clauses are broken"
		case theorem.is_outdated:      theorem.why_not = "its code has changed since its clauses were written"
		case !theorem.has_result:      theorem.why_not = "it returns nothing"
		case theorem.result.type.kind == .Slice: theorem.why_not = "it returns a slice, so only its own ensures can say what that is"
		case slice.any_of_proc(theorem.params[:], takes_procedure): theorem.why_not = "one of its parameters is a procedure"
		case len(theorem.variables) > 0: theorem.why_not = fmt.aprintf("it uses the package variable '%s'", name_in_file(theorem.variables[0]))
		case len(theorem.changed) > 0: theorem.why_not = "it changes one of its parameters"
		}
		if theorem.why_not == "" && !theorem.trusted && theorem.may_be_stopped do theorem.why_not = "it can be stopped by an ensure"
		if theorem.why_not == "" && !theorem.trusted do for used in verifier.procs do if theorem.runs[used] {
			if used.may_be_stopped do theorem.why_not = fmt.aprintf("it calls '%s', which can be stopped by an ensure", used.name)
			if !used.supported do theorem.why_not = fmt.aprintf("it calls '%s', which isn't supported", used.name)
			else if used.spec.broken || used.is_outdated do theorem.why_not = fmt.aprintf("it calls '%s', and some clauses of that are broken", used.name)
		}
	}
}

define_procedures :: proc() {
	for theorem in verifier.procs do if theorem.in_clauses && theorem.why_not == "" && may_rely_on(theorem) {
		sorts: [dynamic]^z3.Sort
		for param in theorem.params {
			append(&sorts, sort_of(param.type))
			if param.type.kind == .Slice do append(&sorts, int_sort)
		}
		theorem.open_declaration = function(fmt.tprintf("%s!proc!open", theorem.key), sorts[:], sort_of(theorem.result.type))
		theorem.closed_declaration = function(fmt.tprintf("%s!proc!closed", theorem.key), sorts[:], sort_of(theorem.result.type))
		theorem.declaration = theorem.open_declaration
	}
	in_order := slice.clone(verifier.procs)
	slice.stable_sort_by(in_order, proc(a, b: ^Theorem) -> bool { return len(a.runs) < len(b.runs) })
	for theorem in in_order do if theorem.declaration != nil do define_procedure(theorem)
	for w in verifier.waiting do define_recursive(w.theorem.declaration, w.consts[:], with_exact_strings(revealed(with_real_functions(w.body))))
}

MOST_COPIES :: 8

procedure_arguments :: proc(args: []Value) -> []Term {
	asts: [dynamic]Term
	for arg in args {
		append(&asts, arg.ast)
		if arg.kind == .Slice do append(&asts, arg.len)
	}
	return asts[:]
}

// If the arguments fit in the types of the parameters, and there is no requires, then it always is what the body returns. That is only put
// in its place if it is short: a table like the digits of base 64 would be there again with each use.
apply_procedure :: proc(theorem: ^Theorem, args: []Value, closed: bool, they_fit := false) -> (value: Value) {
	asts := procedure_arguments(args)
	if theorem.inlined.ast != nil && (they_fit || !theorem.is_guarded) {
		replace :: proc(theorem: ^Theorem, a: Term, args: []Term, closed: bool) -> Term {
			a := a
			if closed do for used in verifier.procs do if theorem.runs[used] && used.declaration != nil {
				params: [dynamic]Term
				for i in 0..<z3.get_domain_size(z3_context, used.open_declaration) do append(&params, z3.mk_bound(z3_context, i, z3.get_domain(z3_context, used.open_declaration, i)))
				app := apply(used.closed_declaration, ..params[:])
				a = z3.substitute_funs(z3_context, a, 1, &used.open_declaration, &app)
			}
			return z3.substitute(z3_context, a, u32(len(args)), raw_data(theorem.inlined_params), raw_data(args))
		}
		value = theorem.inlined
		value.ast = replace(theorem, value.ast, asts, closed)
		for a in theorem.inlined_applied do append(&verifier.applied, replace(theorem, a, asts, closed))
		return
	}
	value = {type = theorem.result.type, ast = apply(theorem.closed_declaration if closed else theorem.open_declaration, ..asts[:])}
	append(&verifier.applied, value.ast)
	return
}

evaluate_procedure_use :: proc(node: ^Ast_Node, theorem: ^Theorem, scope: ^Scope) -> (value: Value, ok: bool) {
	if theorem.declaration == nil || !may_rely_on(theorem) {
		if theorem == verifier.theorem || theorem == scope.theorem do clause_error(node, "in its own clauses '%s' can only be used with its parameters, as what it returns", theorem.name)
		else do clause_error(node, "'%s' can't be used here", theorem.name)
		return
	}
	if len(node.children) != len(theorem.params) do return {}, clause_error(node, "'%s' needs %d parameters", theorem.name, len(theorem.params))
	args: [dynamic]Value
	for arg in node.children {
		param := theorem.params[len(args)]
		if param.type == type_typeid {
			given := type_named(arg.text) if arg.type == .Ident else nil
			if given == nil || given != theorem.type_names[param.name[1:]] do return {}, clause_error(arg, "'%s' is polymorphic, and a clause can only use it for the '%s' of its own procedure, not for '%s'", theorem.name, param.name[1:], text_of_node(arg))
			append(&args, Value{type = type_typeid, ast = true_formula, special = given})
			continue
		}
		converted, matches := coerce(evaluate_node(arg, scope) or_return, param.type)
		if !matches && theorem.lit.type.generic do return {}, clause_error(node, "'%s' is polymorphic, and a clause can only use it for the same type parameters. Here '%s' would be '%s' instead of '%s'", theorem.name, param.name, text_of_type(converted.type), text_of_type(param.type))
		if !matches do return {}, clause_error(node, "the parameter '%s' of '%s' has another type", param.name, theorem.name)
		append(&args, stored_int(converted))
	}
	has_requires := false
	for clause in theorem.spec.clauses do has_requires ||= clause.type == .Requires
	return apply_procedure(theorem, args[:], scope.closed, they_fit = !has_requires && theorem.is_short), true // now that all of them have the types of the parameters
}

define_procedure :: proc(theorem: ^Theorem) {
	verifier.theorem, verifier.defining = theorem, theorem
	verifier.returned = {}
	verifier.facts = {}
	defer verifier.defining = nil
	napplied := len(verifier.applied)
	defer resize(&verifier.applied, napplied)
	guard := true_formula
	start := State{path = true_formula}
	args := make([]Value, len(theorem.params))
	for param, i in theorem.params {
		args[i] = variable_value(param.type, fresh_constant(param.name, sort_of(param.type)))
		if param.type.kind == .Slice do args[i].len = fresh_length(param.name)
		guard = and(guard, is_valid(param.type, args[i]))
		append(&start.env, Binding{name = param.name, value = args[i], is_of_caller = is_of_caller(theorem, i), is_nil = false_formula if param.name in theorem.can_be_nil else nil})
	}
	verifier.entry = slice.clone(start.env[:])
	append_named_results(&start, theorem)
	scope := Scope{theorem = theorem, env = verifier.entry, old = verifier.entry}
	for clause in theorem.spec.clauses {
		if clause.type != .Requires || says_disjoint(clause) do continue
		condition, ok := evaluate_clause(clause, &scope)
		if !ok || verifier.clause_has_facts do return
		guard = and(guard, condition)
	}
	assume_pure(functions_in_clauses(&scope, is_after = false, is_relied_on = true))
	consts := procedure_arguments(args)
	real_args := slice.clone(consts)
	pattern := pattern(apply(theorem.open_declaration, ..consts)) if len(consts) > 0 else nil
	add_fact :: proc(theorem: ^Theorem, consts: []Term, pattern: ^z3.Pattern, fact: Term) {
		append(&verifier.facts_of_procedures, Procedure_Fact{theorem, for_all(consts, {pattern}, fact) if len(consts) > 0 else fact})
	}
	open := apply_procedure(theorem, args, false)
	closed := apply_procedure(theorem, args, true)
	is_inlined := false
	defer if !is_inlined do add_fact(theorem, consts, pattern, equal(open.ast, closed.ast))
	if !theorem.trusted {
		verifier.cannot_define = false
		before := len(verifier.applied)
		body := theorem.lit.body.derived_stmt.(^ast.Block_Stmt)
		states: [dynamic]State
		append(&states, start)
		left, ok := execute_statements(body.stmts, states, body.pos.offset, body.close.offset)
		if ok && !verifier.cannot_define && len(left) == 0 && len(verifier.returned) > 0 {
			sorts := make([]^z3.Sort, len(consts))
			for a, i in consts do sorts[i] = sort_in(a)
			unknown := function(fmt.tprintf("%s!proc!unknown", theorem.key), sorts, sort_of(theorem.result.type))
			other := apply(unknown, ..real_args)
			value := other
			#reverse for returned, i in verifier.returned {
				if i == len(verifier.returned) - 1 do value = returned.value.ast
				else do value = if_then_else(returned.path, returned.value.ast, value)
			}
			theorem.body_is_known = true
			if !theorem.runs[theorem] {
				theorem.inlined_params = consts
				theorem.inlined_applied = slice.clone(verifier.applied[before:])
				theorem.inlined = {type = theorem.result.type, ast = value}
				theorem.is_guarded = guard != true_formula
				theorem.is_short = times_written(value, consts, new(map[Term]int)) <= MOST_COPIES
				is_inlined = !theorem.is_guarded
				if is_inlined do return
			}
			add_fact(theorem, consts, pattern, implies(guard, equal(open.ast, value)))
			theorem.declaration = z3.mk_rec_func_decl(z3_context, symbol(fmt.tprintf("%s!proc", theorem.key)), u32(len(sorts)), raw_data(sorts), sort_of(theorem.result.type))
			for i in 0..<len(consts) do real_args[i] = z3.mk_bound(z3_context, u32(i), sorts[i])
			bound := apply(theorem.declaration, ..real_args)
			append(&verifier.replaced, theorem.open_declaration, theorem.closed_declaration)
			append(&verifier.replacements, bound, bound)
			append(&verifier.waiting, Waiting_Definition{theorem, consts, if_then_else(guard, value, other)})
		}
	}
	says := is_valid(theorem.result.type, open)
	// The range check of a recursive pred may need the return type of an
	// Odin call. Keep its guard, without assuming any of its postconditions.
	if theorem.result.type == type_int {
		fact := implies(guard, says)
		if len(consts) > 0 do fact = for_all(consts, {pattern}, fact)
		append(&verifier.result_limits, Procedure_Fact{theorem, fact})
	}
	scope.result = new_clone(open)
	for clause in theorem.spec.clauses do if clause.type == .Ensures && !mentions_ghost(clause.prop) {
		if condition, ok := evaluate_clause(clause, &scope); ok && !verifier.clause_has_facts do says = and(says, condition)
	}
	add_fact(theorem, consts, pattern, implies(guard, says))
}
