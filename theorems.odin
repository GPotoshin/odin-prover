package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"
import "core:time"
import "z3"

/*
The clauses of procedures are proved by symbolic execution: the body is run on unknown parameters, and everything that has to be true
on the way becomes a Check path ==> cond, which holds if Z3 can't satisfy its negation. These are

	- the ensures clauses at every return, and the requires clauses of a called procedure. After the call only its ensures are known.
	- the invariants, before a loop and after any iteration. After the loop only they and the negated condition are known.
	- the bounds of every index, that nothing is divided by zero, and that unreachable() and panic() are never reached
	- with a decreases clause, that every iteration and every recursive call makes something smaller

A lemma is proved the same way without a body, and it can use itself for something smaller: for all of that, or only for what it says
with 'use itself(...)'.

Everything that isn't supported has to end in unsupported(), never in a wrong formula.
*/

Theorem :: struct {
	name: string,
	key: string, // the name in the text of the package, no other one has the same, see names.odin
	owner: ^Package,
	real: ^Theorem,
	facts: []Fact,
	schemas: [Schema]Schema_Count,
	strategies: [Strategy]Strategy_Count,
	lit: ^ast.Proc_Lit,
	lemma: ^Pred,
	offset, line: int,
	is_discovered, is_about_axioms: bool,
	is_about_definitions: bool, // see unused_definitions()
	written_in: ^Source_File, // the proof file with its clauses, or nil if they are with the code
	using signature: Signature,
	using written: Written,
	using progress: Progress,
	using used_in_clauses: Used_In_Clauses,
}

Signature :: struct {
	params: []Param,
	result: Param,
	results: []Param,
	initial: map[string]^ast.Expr, // of the results that don't start as zero
	type_names: map[string]^Type,
	has_result, has_names, supported: bool,
	has_utf16: bool,
	variables, own_variables: [dynamic]string, // of the package, see package_variables.odin. The own ones are in its text
	tables: [dynamic]string, // the ones of them that nobody changes, as far as it is known
}

Written :: struct {
	spec: Spec,
	loops: map[int]Spec,
	ghosts: [dynamic]Ghost,
	constants: map[string]^ast.Expr,
	changed: map[string]bool,
	can_be_nil: map[string]bool, // the ones of them that somebody may give nil, see can_get_nil()
	resized: map[string]bool, // the ones of them that are a ^[dynamic]T and may get another length
	disjoint: map[[2]string]bool, // a separate requires for each group, never transitive
	only_elements: map[string]bool, // a struct with slices that isn't a pointer, and somebody writes to these
	length_only, changed_ghosts: map[string]bool,
	changes: ^Changes, // what the body writes
	is_failure_in_cache, is_outdated, is_marked, trusted, may_be_stopped: bool,
}

Proof_State :: enum u8 {
	Not_Needed,
	Not_Tried,
	Postponed,
	Not_Proved,
	Proved,
	In_Cache,
}

is_proved :: proc(theorem: ^Theorem) -> bool { return theorem.state == .Proved || theorem.state == .In_Cache }

Progress :: struct {
	state: Proof_State,
	calls: [dynamic]^Theorem,
	calls_at_start: []^Theorem,
	found: map[^Theorem]bool,
	for_all: map[^Theorem]bool, // the lemmas in a 'use forall x :: lemma(x)'
	relies_on: [dynamic]^Pred,
	endings: []Way_To_End,
	assumed: [dynamic]string, // about procedures that it gets, see procedure_values.odin
	found_axioms: map[^Pred]bool,
	guesses: []string,
	how: How,
	entry: ^Log_Entry,
	together: []^Theorem, // the lemmas that are proved at the same time as this one, see prove_together()
	way: ^Ast_Node, // what gets smaller then
	time_before, time: time.Duration,
	known_below: int,
	is_right_together, was_together: bool,
	budget_hit, interrupted: bool,
	is_ieee: bool, // see ieee.odin
	with_numbers: ^Theorem_Result, // what came out before it was tried with the bits
	is_wrong, is_reliable, may_not_end, has_floats, is_up_to_callers, has_bits, is_second_try, has_failed, was_explored, was_run: bool,
	unseen: int, // how many clauses no run says anything about, with -test
}

Ghost :: struct {
	offset: int,
	clauses: [dynamic]Clause,
}

Label :: struct {
	name: string,
	env: []Binding,
}

State :: struct {
	env: [dynamic]Binding,
	path: Term,
	labels: [dynamic]Label,
	round: ^Round,
	abstract: bool, // some values are only known from clauses, because of a loop or a call
	memory: Term, // the largest number of any memory until now, see slices_in_structs.odin
	result: Value, // while the deferred statements are done after a return
}

Check :: struct {
	path, condition: Term,
	line: int,
	goal: Goal,
	env: []Binding,
	locals: []Binding, // like env, but also at a return, where env only has what the caller knows
	result: Value,
	round: ^Round,
	candidate: int,
	way: int, // in verifier.inductions
	abstract, has_facts: bool,
	is_guidance: bool, // see defined.odin
	is_about_requires: bool, // proved would be bad, because then no input satisfies them
}

Limited_Type :: struct {
	type: ^Type,
	fact: Term,
}

Proof :: struct {
	measure: []Term,
	depth_facts: [dynamic]Term,
	checks: [dynamic]Check,
	candidates: [dynamic]Candidate,
	loops: int, // so many were executed
	endings: [dynamic]^Ending,
	ending: ^Ending,
	eventual: ^Value, // the result, for an invariant
	ways: []^Ast_Node, // what could get smaller. A nil is for a lemma that says itself where it uses itself
	later: f32, // see later_with_lemmas()
	inductions: [dynamic]Induction, // for the first one of these, and for the others as soon as they are tried
	helper: Helper,
	has_open_candidates: bool,
	worlds: [dynamic][]bool, // the candidates that were used at some time, see proofs.odin
	runs: Runs,
	runs_job: Runs_Job,
	rival: Rival,
	job_pipe: Pipe, // to whoever wants the result of this theorem
	numbers_to_try: []i128, // by the next runs, see runs_like_examples
	has_tried_examples, wants_cores: bool,
	proof_started: time.Tick,
	slowest_check: Spot,
	is_lean, is_patient, is_one_of_many: bool,
	questions: map[^z3.Func_Decl]bool, // the hidden preds like is_prime(n), with a quantifier about numbers
}

// The first part is about the package and is ready before any proof starts. Every theorem has its own process, with its own copy.
Verifier :: struct {
	path: string,
	key: string, // of its cache, see load_package()
	file: ^ast.File,
	sources: []Source_File,
	procs, helpers, lemma_theorems, all: []^Theorem,
	rules: [dynamic]Known_Result,
	is_rule: map[^Theorem]bool,
	used_rules: map[Term]bool,
	looked_for_rules: bool,
	procs_named, helpers_named: map[string]^Theorem,
	about_axioms: ^Theorem,
	without_code: [dynamic]^Theorem, // that one, and what unused_definitions() gives
	has_missing_names, has_maps, looked_for_maps: bool,
	variables: map[string]^Package_Variable,
	other_names: map[^ast.Proc_Lit][]Other_Name,
	local_names: map[^ast.Proc_Lit]Local_Names,
	written: map[Parameter]bool, // see is_written()
	calls_are_complete: bool,
	using definitions: Definitions,
	cache: Cache,
	using proof: Proof,
	using execution: Execution,
	using known_types: Known_Types,
	using quantified: Quantified,
	using hard_parts: Hard_Parts,
	using reals: Reals,
	using known_facts: Known_Facts,
	using defined_procedures: Defined_Procedures,
	strings: Strings,
	memories: Memories,
}

verifier: ^Verifier

relied_on :: proc(theorem: ^Theorem) -> []^Theorem {
	found: [dynamic]^Theorem
	append(&found, real(theorem))
	for i := 0; i < len(found); i += 1 do for callee in found[i].calls do add_once(&found, real(callee))
	return found[:]
}

is_chosen :: proc(name: string) -> bool {
	names := options.only
	if names == "" do return true
	for chosen in strings.split_iterator(&names, ",") do if strings.trim_space(chosen) == name do return true
	return false
}

clauses_of :: proc(theorem: ^Theorem) -> []^Clause {
	clauses: [dynamic]^Clause
	add :: proc(clauses: ^[dynamic]^Clause, more: []Clause) { for &clause in more do append(clauses, &clause) }
	if theorem.lemma != nil do add(&clauses, theorem.lemma.hints[:])
	else {
		add(&clauses, theorem.spec.clauses[:])
		for loop in find_loops(theorem.lit.body) do if spec, has_clauses := &theorem.loops[loop.pos.offset]; has_clauses do add(&clauses, spec.clauses[:])
		for &ghost in theorem.ghosts do add(&clauses, ghost.clauses[:])
	}
	return clauses[:]
}

clauses_with :: proc(type: Clause_Type) -> []Clause {
	found: [dynamic]Clause
	for clause in verifier.theorem.spec.clauses do if clause.type == type do append(&found, clause)
	return found[:]
}

line_of :: proc(theorem: ^Theorem) -> int { return theorem.lit.pos.line if theorem.lemma == nil else theorem.lemma.place.line }

AXIOMS :: "the axioms"

// If all of the axioms together are impossible then they would prove anything, so this looks for a proof of that.
execute_axioms :: proc() -> bool {
	theorem := verifier.theorem
	state := State{path = true_formula}
	for closed in ([2]bool{true, false}) do for axiom in verifier.axioms {
		scope := Scope{theorem = theorem, may_use = true, closed = closed}
		use := make_call(axiom.place.line, axiom.name, axiom.params[:])
		says: Value
		if len(axiom.params) == 0 do says = evaluate_node(use, &scope) or_return
		else {
			all := for_all_parameters(axiom, use)
			says = evaluate_quantifier(all, last(all), &scope) or_return
		}
		assume(&state, says.ast)
		some := Scope{theorem = theorem, may_use = true, closed = closed}
		env: [dynamic]Binding
		for name, i in axiom.params {
			type := named_type(axiom.place, axiom.types[i], allow_slice = true) or_return
			append(&env, Binding{name = name, value = fresh(&state, name, type)})
		}
		some.env = env[:]
		assume(&state, (evaluate_node(use, &some) or_return).ast)
	}
	theorem.state = .Not_Proved
	must_be_true(&state, false_formula, line_of(theorem), {kind = .Axioms})
	return true
}

// Everything is assumed that smaller parameters would make true, if there is a decreases.
execute_lemma :: proc() -> bool {
	theorem, lemma := verifier.theorem, verifier.theorem.lemma
	verifier.inductions, verifier.ways, verifier.clause_uses = nil, nil, {}
	for name in names_in(lemma) do theorem.type_names[name] = unknown_type(name, is_any_integer(lemma, name))
	verifier.type_names = theorem.type_names
	types := make([]^Type, len(lemma.params))
	for name, i in lemma.types do types[i] = named_type(lemma.place, name, allow_slice = true) or_return
	state := State{path = true_formula}
	for name, i in lemma.params do append(&state.env, Binding{name = name, value = fresh(&state, name, types[i])})
	for c in verifier.heap_columns do if is_about_heap(lemma) do append(&state.env, Binding{name = c.name, value = fresh(&state, c.name, c.type), ghost_type = c.type}) // it is for every heap
	verifier.entry = slice.clone(state.env[:])
	scope := Scope{theorem = theorem, env = state.env[:]}
	if ways := ways_to_get_smaller(theorem); len(ways) > 0 {
		verifier.measure = evaluate_measure(ways[0], &scope) or_return
		for fact in verifier.depth_facts do assume(&state, fact)
		names_itself := false
		for clause in lemma.hints {
			node := clause.prop
			for node.type == .Forall || node.id == .Implies do node = last(node)
			names_itself ||= !clause.is_off && clause.type == .Use && is_call(node) && node.text == theorem.key
		}
		// First with nothing but that, and what else is assumed has to get smaller in the same way.
		verifier.ways = slice.clone([]^Ast_Node{nil, ways[0]}) if names_itself else ways
		if len(lemma.params) > 0 do append(&verifier.inductions, induction_by(verifier.ways[0], &scope) or_return)
	}
	says := lemma.body
	facts := false
	verifier.is_claimed = true
	required: [dynamic]Clause
	if says.id == .Implies {
		append(&required, Clause{type = .Requires, prop = first(says), line = first(says).line})
		verifier.clause_has_facts = false
		verifier.is_required = true
		requires := evaluate_node(says.children[0], &scope) or_return
		verifier.is_required = false
		if requires.kind != .Bool do return clause_error(says.children[0], "a lemma has to be a proposition")
		note_lemma(first(says), scope, state)
		assume(&state, requires.ast)
		facts = verifier.clause_has_facts
		says = last(says)
	}
	if !lemma.is_real do begin_with_floats(state.env[:], required[:], &scope, line_of(theorem))
	if theorem.has_floats do scope.known = state.path
	witnesses: [dynamic]Value
	for clause in lemma.hints do if !clause.is_off {
		if clause.type == .Witness {
			append(&witnesses, evaluate_node(clause.prop, &scope) or_return)
			continue
		}
		condition := evaluate_clause(clause, &scope, is_claimed = clause.type == .Assert) or_return
		if clause.type == .Assert do must_be_true(&state, condition, clause.prop.line, {kind = .Assert, clause = clause.text}, facts || verifier.clause_has_facts)
		assume(&state, condition)
	}
	note_lemma(says, scope, state)
	verifier.witnesses = witnesses[:]
	defer verifier.witnesses = nil
	for node in conjuncts_of_node(says) {
		verifier.clause_has_facts, verifier.is_claimed = false, true
		before := position_in_log()
		value, is_right := evaluate_node(node, &scope)
		if is_right && value.kind != .Bool do is_right = clause_error(node, "a lemma has to be a proposition")
		if !is_right {
			if position_in_log() == before do not_verified(line_of(theorem), "some of what it says is broken")
			return false
		}
		must_be_true(&state, value.ast, node.line, {kind = .Lemma}, facts || verifier.clause_has_facts)
	}
	finish_facts()
	theorem.state = .Not_Proved
	return true
}

// Does everything in it fit where a number of the code meets one without a limit? See defined.odin.
note_lemma :: proc(says: ^Ast_Node, scope: Scope, state: State) {
	scope := scope
	scope.known = state.path
	note_use(.Ensures, slice.clone([]Clause{{type = .Ensures, prop = says, text = text_of_node(says), line = says.line}}), scope, says.line)
}

execute_procedure :: proc() -> bool {
	theorem := verifier.theorem
	if theorem.is_outdated do return not_verified(line_of(theorem), "its code has changed since its clauses were written, see above")
	if theorem.spec.broken do return not_verified(line_of(theorem), "some of its clauses are broken")
	if !theorem.supported do return false
	// A trusted contract still has to load. Its body is not verified.
	if theorem.trusted {
		theorem.state = .Not_Proved
		return true
	}
	// A standalone slice is modeled as a separate array. It may also
	// expose cells of a node's child slice, even through a second view.
	for c in verifier.heap_columns do if c.field == "#cells" && (theorem.changed_ghosts[c.name] || len(theorem.changed) != 0) {
		for param in theorem.params {
			t := param.type
			if t.kind == .Slice && may_overlap(t.element, c.type.element) || t.record != nil && len(t.record.heap_fields) == 0 && has_inside(t, {.Slice}) {
				return unsupported(theorem.lit.pos, "a slice in '%s' may overlap a writable heap slice", param.name)
			}
		}
	}
	verifier.type_names = theorem.type_names
	start := State{path = true_formula, memory = int_const(0)}
	for param, i in theorem.params {
		append(&start.env, Binding{name = param.name, value = fresh_real(&start, param.name, param.type), is_of_caller = is_of_caller(theorem, i)})
		if can_be, is_pointer := theorem.can_be_nil[param.name]; is_pointer do start.env[i].is_nil = fresh_constant(fmt.tprintf("%s is nil", param.name), bool_sort) if can_be else false_formula
		for other in theorem.params[:i] {
			if param.type.kind != .Slice || other.type.kind != .Slice do continue
			if theorem.disjoint[{param.name, other.name}] || !needs_separation(theorem, param.name, other.name) do continue
			if !may_overlap(param.type.element, other.type.element) do continue
			written, second := param.name, other.name
			if !theorem.changed[written] do written, second = second, written
			return unsupported(theorem.lit.pos, "writing '%s', which may overlap '%s', without 'requires is_disjoint(%s, %s)'", written, second, written, second)
		}
	}
	for param, i in theorem.params {
		if known := known_constant(theorem, param); known != nil do start.env[i].value.ast = known
		never, is_condition := is_never_nil(theorem, param)
		if never do assume(&start, is_a_procedure(start.env[i].value))
		if never && is_condition do add_once(&theorem.assumed, fmt.aprintf("if '%s' isn't nil", param.name))
	}
	begin_memories(&start, theorem)
	ghosts := fresh_ghosts(&start)
	verifier.entry = with_ghosts(start.env[:], ghosts)
	append_named_results(&start, theorem)
	append(&start.env, ..ghosts)
	nensures := 0
	verifier.clause_uses = {}
	scope := Scope{theorem = theorem, env = verifier.entry, old = verifier.entry}
	of_types := start.path
	for clause in theorem.spec.clauses do if !clause.is_off {
		switch clause.type {
		case .Trusted:
		case .Decreases:
			if verifier.measure != nil do return not_verified(line_of(theorem), "there can only be one decreases")
			verifier.measure = evaluate_measure(clause.prop, &scope) or_return
		case .Requires:
			if says_disjoint(clause) && is_about_owners(theorem, clause) do continue
			assume(&start, evaluate_clause(clause, &scope, is_claimed = true) or_return)
			verifier.requires_facts ||= verifier.clause_has_facts
		case .Ensures:
			nensures += 1
			for part in conjuncts_of_node(clause.prop) do if part.id == .Eq do for side, i in part.children {
				other := part.children[1 - i]
				if side.type != .Ident || side.text != name_of_result(theorem) || other.type != .Func || other.text != theorem.key || len(other.children) != len(theorem.params) do continue
				is_same := true
				for argument, j in other.children do is_same &&= argument.type == .Ident && argument.text == theorem.params[j].name
				if is_same do tell(.Note, clause.line, theorem.name, "'%s' only says that it returns what it returns", text_of_node(part))
			}
		case .Modifies:
			nensures += 1
			if verifier.has_regions do continue
			verifier.has_regions = true
			verifier.regions = regions_of(theorem, &scope) or_return
		case .Invariant: return not_verified(line_of(theorem), "an invariant belongs to a loop")
		case .Where:
		case .Assert, .Use, .Label, .Ghost, .Witness: return not_verified(line_of(theorem), "assert, use, label and ghost belong into the procedure")
		}
	}
	assume_pure(functions_in_clauses(&scope, is_after = false, is_relied_on = true))
	begin_with_floats(verifier.entry, theorem.spec.clauses[:], &scope, line_of(theorem))
	in_requires := scope
	in_requires.known = of_types
	note_use(.Requires, theorem.spec.clauses[:], in_requires, line_of(theorem))
	if has_requires(theorem) do append(&verifier.checks, Check{path = start.path, condition = false_formula, line = theorem.lit.pos.line, is_about_requires = true, has_facts = verifier.requires_facts})
	if verifier.measure == nil && theorem.runs[theorem] {
		verifier.ending = ending_of_recursion(theorem)
		start_ending(verifier.ending, verifier.entry)
		append(&verifier.endings, verifier.ending)
	}
	body := theorem.lit.body.derived_stmt.(^ast.Block_Stmt)
	states: [dynamic]State
	append(&states, start)
	states = execute_statements(body.stmts, states, body.pos.offset, body.close.offset) or_return
	if len(states) > 0 && theorem.has_result do return unsupported(body.close, "a missing return")
	if theorem.lit.type.diverging do for &state in states do must_be_true(&state, false_formula, body.close.line, step("it gets to its end, and its type says '-> !'"))
	for &state in states do execute_return(&state, {}, body.close.line) or_return
	if nensures == 0 && len(verifier.checks) == (1 if has_requires(theorem) else 0) && !theorem.in_clauses && !theorem.is_marked && !theorem.lit.type.diverging {
		return not_verified(line_of(theorem), "there is nothing to prove, it has no ensures")
	}
	finish_facts()
	theorem.state = .Not_Proved
	return true
}

unsupported :: proc(pos: tokenizer.Pos, what: string, args: ..any) -> (ok: bool) {
	return not_verified_as(.Unsupported, pos.line, "%s isn't supported", fmt.tprintf(what, ..args) if len(args) > 0 else what)
}

quoted :: proc(node: ^ast.Node) -> string {
	code := code_of(node)
	line := strings.trim_space(code[:strings.index_byte(code, '\n')] if strings.contains(code, "\n") else code)
	return fmt.tprintf("'%s'", line)
}

parameter_type :: proc(theorem: ^Theorem, expr: ^ast.Expr, field: ^ast.Field) -> (type: ^Type, ok: bool) {
	if plain_name(expr) == "string16" && theorem.lit.body != nil && !theorem.trusted {
		for ident in field.names do if !reads_code_units(theorem, plain_name(ident)) {
			return nil, unsupported(field.pos, "using a string16 parameter except for len and indexed reads")
		}
		theorem.has_utf16 = true
		return unique_type({kind = .Slice, element = type_of_sized(16)}), true
	}
	return read_type(expr, field.pos)
}

// Odin indexes string16 in UTF-16 code units. Only these observations
// coincide with a slice of u16. In particular a range may decode runes.
reads_code_units :: proc(theorem: ^Theorem, name: string) -> bool {
	body := theorem.lit.body
	allowed: map[^ast.Expr]bool
	for index in find_all(body, ^ast.Index_Expr) do allowed[strip_parens(index.expr)] = true
	for call in find_all(body, ^ast.Call_Expr) do if len(call.args) == 1 && built_in_called(call) == "len" && !is_declared_in(theorem, "len") {
		allowed[strip_parens(call.args[0])] = true
	}
	for assign in find_all(body, ^ast.Assign_Stmt) do for lhs in assign.lhs {
		if part, indexed := strip_parens(lhs).derived_expr.(^ast.Index_Expr); indexed && plain_name(strip_parens(part.expr)) == name do return false
	}
	for id in find_all(body, ^ast.Ident) do if id.name == name && !allowed[id] do return false
	return true
}

promoted_by :: proc(record: ^Record, name: string) -> int {
	owner, found := record.promotions[name]
	return owner if found else -1
}

read_signature :: proc(theorem: ^Theorem) -> (ok: bool) {
	type := theorem.lit.type
	outer := verifier.type_names
	verifier.type_names = theorem.type_names
	defer {
		theorem.type_names = verifier.type_names
		verifier.type_names = outer
	}
	read_where(theorem) or_return
	params: [dynamic]Param
	if type.params != nil {
		for field in type.params.list {
			param_type: ^Type
			if field.type != nil {
				// A ^[dynamic]T is like a local dynamic array here. Nobody can give it nil: that needs a variable, and those aren't supported.
				type := field.type
				if pointer, is_pointer := type.derived_expr.(^ast.Pointer_Type); is_pointer && pointer.tag == nil {
					if _, is_dynamic := pointer.elem.derived_expr.(^ast.Dynamic_Array_Type); is_dynamic do type = pointer.elem
				}
				param_type = parameter_type(theorem, type, field) or_return
			}
			else do param_type = type_of_default(field.default_value)
			for field_name in field.names {
				name, type := name_of_identifier(field_name) or_return, param_type
				if type == type_typeid {
					if type_of_types(field) == nil do return unsupported(field.pos, "a typeid that is only known when the program runs")
					name = fmt.aprintf("$%s", name) // T itself is the name of a type here, and no variable
				}
				// The same for a pointer to a struct that is changed here: it is the variable of somebody else.
				if type != nil && type.kind == .Pointer && !heap_pointer(type) && writes_through(theorem.lit, name) {
					type = type_behind(type)
					theorem.changed[name], theorem.can_be_nil[name] = true, can_get_nil(theorem, name, field)
				}
				// m.cells[i] = x changes what the caller has too if m isn't a pointer, but nothing else of it can be changed.
				is_value := type != nil && type.kind == .Record && !is_map_type(type) && has_inner_slices(type) && !theorem.changed[name]
				if is_value && writes_through(theorem.lit, name) do theorem.changed[name], theorem.only_elements[name] = true, true
				append(&params, Param{name, type})
			}
		}
	}
	add_package_variables(theorem, &params) or_return
	theorem.params = params[:]
	for clause in theorem.spec.clauses do if says_disjoint(clause) {
		for name, i in clause.prop.children {
			for other in clause.prop.children[:i] {
				if other.text == name.text do return clause_error(name, "the same slice appears twice in 'is_disjoint'")
				theorem.disjoint[{name.text, other.text}] = true
				theorem.disjoint[{other.text, name.text}] = true
			}
		}
	}
	if type.results == nil do return true
	count := 0
	for field in type.results.list do count += max(len(field.names), 1)
	if count > 1 do return read_results(theorem, type.results)
	for field in type.results.list {
		theorem.has_result = true
		theorem.result.type = type_of_result(field) or_return
		read_initial(theorem, field, theorem.result.type) or_return
		if len(field.names) == 1 do theorem.result.name = name_of_identifier(field.names[0]) or_return
		if theorem.result.name == "_" do theorem.result.name = ""
		is_taken := theorem.result.name == ""
		for param in theorem.params do is_taken ||= param.name == "result"
		if !is_taken do for clause in clauses_of(theorem) do name_the_result(clause.prop, theorem.result.name)
	}
	return true
}

name_the_result :: proc(node: ^Ast_Node, name: string) {
	if node == nil || node.type == .Let && node.text == "result" do return
	for child in node.children do if child.type == .Var && child.text == "result" do return
	if node.type == .Ident && node.text == "result" do node.text = name
	for child in node.children do name_the_result(child, name)
}

says_disjoint :: proc(clause: Clause) -> bool {
	if clause.type != .Requires || clause.prop.type != .Func || clause.prop.id != .None || clause.prop.text != "is_disjoint" do return false
	for child in clause.prop.children do if child.type != .Ident do return false
	return true
}

// Then nobody has to ask for the memory: two slices in variables never share any.
is_about_owners :: proc(theorem: ^Theorem, clause: Clause) -> bool {
	for child in clause.prop.children do for param in theorem.params do if param.name == child.text && (param.type.kind != .Slice || has_inner_slices(param.type)) do return false
	return true
}

// What gets smaller, as integers: the first one that isn't the same has to be smaller, and not from below zero.
assume :: proc(state: ^State, fact: Term) { state.path = and(state.path, with_all_pairs(fact)) }

// The program stops if this is false, so the code after it can rely on it. For anything else that would be a mistake.
has_to_hold :: proc(state: ^State, condition: Term, line: int, what: string, has_facts := false) {
	if verifier.defining != nil || verifier.is_quiet do return
	must_be_true(state, condition, line, step(what), has_facts)
	assume(state, condition)
}

must_be_true :: proc(state: ^State, condition: Term, line: int, goal: Goal, has_facts := false) {
	if verifier.defining != nil || verifier.is_quiet do return
	goal := goal
	goal.called_from = verifier.called_from
	add_checks(state, condition, line, goal, slice.clone(state.env[:]), {}, has_facts)
}

add_checks :: proc(state: ^State, condition: Term, line: int, goal: Goal, env: []Binding, result: Value = {}, has_facts := false) {
	locals := slice.clone(state.env[:])
	for part in parts_of(with_all_pairs(condition, is_assumed = false)) do append(&verifier.checks, Check{
		path = with_witnesses(state.path, part, state.env[:]), condition = part, line = line, goal = goal, env = env, locals = locals, result = result, abstract = state.abstract, round = state.round, has_facts = has_facts,
	})
}

parts_of :: proc(condition: Term) -> []Term {
	parts: [dynamic]Term
	add :: proc(parts: ^[dynamic]Term, a: Term) {
		if is_operation(a, z3.OP_AND) {
			for part in arguments(a) do add(parts, part)
		} else do append(parts, a)
	}
	add(&parts, condition)
	return parts[:]
}

has_requires :: proc(theorem: ^Theorem) -> bool {
	for clause in theorem.spec.clauses do if clause.type == .Requires && !says_disjoint(clause) do return true
	for param in theorem.params do if has_type_invariant(param.type) do return true
	return false
}
