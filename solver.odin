package main

import "core:fmt"
import "core:slice"
import "core:sync"
import "core:time"
import "z3"

/*
One attempt, in a process of its own: it puts together what Z3 is asked for a check, asks, and writes the answer to a pipe. Everything that makes a
question easier happens in solve(): what is known gets shorter, the k of an 'exists k' is calculated, and preds are only opened as far as needed.
*/

Strategy :: enum {
	Unfold, // preds are only replaced by their bodies once, see define_once()
	Products, // the same, and inequalities of real numbers are multiplied with each other, see products.odin
	Unfold_Hypothesis, // and also the ones in the hypothesis of an induction
	Smallest_Example, // the same as Unfold, but if there is a counterexample then there is a smallest one, see smaller_values()
	Unfold_With_Lemmas, // and with all the lemmas from above, and for a lemma an induction, see automatic_lemmas.odin
	Recursive, // preds are recursive functions of Z3, which can find an example
	Recursive_With_Facts,
	Small_Examples, // the same, where lists and trees only have a few nodes. It can't prove anything
	Everything,
	Examples_With_Facts,
}

uses_recursive_functions :: proc() -> bool {
	if len(verifier.definitions_of_preds) > 0 do return true
	for fact in verifier.facts_of_procedures do if may_rely_on(fact.theorem) do return true
	return false
}

has_hard_functions :: proc(formula: Term, strategy: Strategy) -> bool {
	if revealed(formula) != formula do return true
	if strategy in UNFOLDS do for definition in verifier.definitions_of_preds do if revealed(definition) != definition do return true
	return false
}

// Most proofs need only a few of the definitions, and are a lot faster if there is nothing else. So half of the attempts begin with a short
// and lean one: some preds are hidden, and there are no general facts about nodes.
can_be_lean :: proc(attempt: Attempt, formula: Term) -> bool {
	if attempt.strategy == .Products && !verifier.has_reals || attempt.seed % 2 == 1 || .Lean in attempt.without do return false
	if has_hard_functions(formula, attempt.strategy) do return true
	return attempt.strategy in UNFOLDS && len(facts_about_nodes(formula, true)) > len(facts_about_nodes(formula, false))
}

question: string // for the log
lean_question: Lean_Question

mark_of_candidate :: proc(i: int) -> Term { return z3.mk_const(z3_context, z3.mk_string_symbol(z3_context, fmt.ctprintf("candidate!%d", i)), bool_sort) }

// The same proof again, to find out what it needs. After the answers come the numbers of the candidates.
find_core :: proc(attempt: Attempt, formulas: []Term) {
	any := false_formula
	for formula in formulas do any = or(any, formula)
	verifier.is_lean = false
	solver, result := solve(any, attempt.strategy, time_for(attempt), attempt.seed, attempt.is_strict)
	for _ in formulas do write_answer(attempt, PROVED if result == .L_FALSE else GAVE_UP)
	if result != .L_FALSE do return
	core := z3.solver_get_unsat_core(z3_context, solver)
	z3.ast_vector_inc_ref(z3_context, core)
	for i in 0..<z3.ast_vector_size(z3_context, core) do for candidate, j in verifier.candidates do if j > 0 && candidate.is_used && mark_of_candidate(j) == z3.ast_vector_get(z3_context, core, i) {
		number := u16le(j)
		write_all(attempt.pipe, slice.to_bytes([]u16le{number}))
	}
}

// Which of the candidates that were used are really needed? What the checks need, and what the checks about these need, and so on.
needed_candidates :: proc(work: ^time.Duration) -> []bool {
	checks := verifier.checks[:]
	states := make([]Check_State, len(checks))
	positions: [dynamic]int
	for check, i in checks do if !check.is_about_requires && (check.candidate == 0 || verifier.candidates[check.candidate].is_used) do append(&positions, i)
	verifier.wants_cores = true
	attempts, _ := attempts_as_before(states, positions[:])
	decide(states, positions[:], .As_Before, work, attempts)
	verifier.wants_cores = false
	// If replay produced no proof, keep every guard in the path.
	guards := guards_in_paths()
	roots: [dynamic]int
	for i in positions {
		if checks[i].candidate == 0 do append(&roots, i)
		if .Proved not_in states[i].flags do continue
		core := states[i].core
		used: [dynamic]int
		for at := 0; at + 2 <= len(core); at += 2 do append(&used, int(core[at]) | int(core[at+1]) << 8)
		guards[i] = used[:]
	}
	for check, i in checks do if check.candidate > 0 && !verifier.candidates[check.candidate].is_used do guards[i] = nil
	needed := reachable_candidates(guards, roots[:], checks, len(verifier.candidates))
	for &keep, i in needed do keep &&= verifier.candidates[i].is_used
	return needed
}

make_attempt :: proc(attempt: Attempt) {
	use_world(attempt.world)
	for &candidate in verifier.candidates do if .Candidates in attempt.without || .Guesses in attempt.without && candidate.is_guess do candidate.is_used = false
	only_lemmas, uses_rules = attempt.lemmas, attempt.strategy == .Unfold_With_Lemmas && attempt.variant == 0 && verifier.theorem.lemma != nil && has_programs()
	if attempt.strategy == .Unfold_With_Lemmas && !uses_rules do find_automatic_lemmas(&verifier.checks[attempt.checks[0]], attempt.variant)
	formulas := make([]Term, len(attempt.checks))
	for &formula, i in formulas {
		formula = formula_for(verifier.checks[attempt.checks[i]], attempt.strategy, attempt.variant)
		if attempt.strategy == .Smallest_Example do formula = and(formula, nothing_smaller(verifier.checks[attempt.checks[i]], formula, attempt.variant == 1))
		if attempt.is_strict do formula = with_strict_patterns(formula)
	}
	if verifier.wants_cores {
		find_core(attempt, formulas)
		return
	}
	if options.log_z3 {
		check := verifier.checks[attempt.checks[0]]
		question = fmt.aprintf(", %s, %s, %s", verifier.theorem.name, place(check.line), success_of(goal_of(check))) if len(attempt.checks) == 1 else fmt.aprintf(", %s, %d checks at once", verifier.theorem.name, len(attempt.checks))
	}
	answers := make([]byte, len(formulas))
	verifier.is_lean = false
	for formula in formulas do verifier.is_lean ||= can_be_lean(attempt, formula)
	if len(formulas) > 1 && .Together not_in attempt.without do answer_together(attempt, formulas, answers)
	for formula, i in formulas {
		if answers[i] != 0 {
			write_answer(attempt, answers[i])
			continue
		}
		detours := Detours{.Together} if len(formulas) > 1 else {}
		verifier.is_lean = can_be_lean(attempt, formula)
		lean_question = .None
		attempt := attempt
		attempt.milliseconds = time_for(attempt)
		if attempt.is_first && len(formulas) > 1 do attempt.milliseconds /= 2 // nearly all that are proved then need less
		if attempt.strategy == .Products && (attempt.variant > 0 || attempt.lemmas != "") do wants_lemmas = {check = verifier.checks[attempt.checks[i]], is_wanted = true}
		begin := time.tick_now()
		begin_to_ask(attempt, verifier.checks[attempt.checks[i]])
		solver, result := solve(formula, attempt.strategy, min(attempt.milliseconds, SHORT_MILLISECONDS) if verifier.is_lean else attempt.milliseconds, attempt.seed, attempt.is_strict)
		if known_answer != 0 {
			write_answer(attempt, known_answer)
			continue
		}
		if wants_lemmas.is_wanted && result == .L_FALSE && attempt.lemmas == "" do only_with_needed_lemmas(attempt, formula, begin)
		if verifier.is_lean do lean_question = .Too_Slow if is_out_of_time else .Gave_Up
		if verifier.is_lean && result != .L_FALSE && (attempt.is_lean || !is_out_of_time && attempt.is_first && !has_hard_functions(formula, attempt.strategy)) {
			write_answer(attempt, UNKNOWN if is_out_of_time else LEAN_GAVE_UP)
			continue
		}
		if verifier.is_lean && result != .L_FALSE {
			verifier.is_lean = false
			detours += {.Lean}
			delete_solver(solver)
			solver, result = solve(formula, attempt.strategy, attempt.milliseconds, attempt.seed)
		}
		// What Z3 looks at first decides what it finds, so if it gives up at once then other random numbers may be enough.
		if verifier.checks[attempt.checks[i]].candidate == 0 && attempt.strategy in UNFOLDS && attempt.strategy != .Products {
			for try in u32(1)..=QUICK_TRIES {
				if result != .L_UNDEF || is_out_of_time || time.tick_since(begin) > QUICK_MILLISECONDS * time.Millisecond do break
				delete_solver(solver)
				solver, result = solve(formula, attempt.strategy, attempt.milliseconds, attempt.seed + 2 * try)
			}
		}
		is_stopped := is_out_of_time
		answer: byte = UNKNOWN
		if result == .L_FALSE do answer = GAVE_UP if attempt.strategy == .Small_Examples else PROVED | transmute(u8)detours
		else if result == .L_TRUE && attempt.strategy not_in UNFOLDS do answer = HAS_EXAMPLE if is_example(solver, verifier.checks[attempt.checks[i]]) else GAVE_UP
		else if !is_stopped do answer = GAVE_UP
		if answer == HAS_EXAMPLE && len(formulas) == 1 {
			forget_messages(log_entry)
			log_example(solver, verifier.checks[attempt.checks[0]])
			if has_unknown_number do answer = GAVE_UP
		}
		write_answer(attempt, answer)
		if answer >= PROVED && attempt.strategy == .Unfold_With_Lemmas do write_all(attempt.pipe, transmute([]byte)(names_of_lemmas(automatic_lemmas[:]) if was_known else needed_lemmas(solver)))
		if answer >= PROVED && attempt.strategy == .Products do write_all(attempt.pipe, transmute([]byte)names_of_lemmas(automatic_lemmas[:]))
		if answer == HAS_EXAMPLE && len(formulas) == 1 do write_all(attempt.pipe, transmute([]byte)text_of_messages(all_messages()))
	}
}

Wants_Lemmas :: struct {
	check: Check,
	is_wanted: bool,
}

wants_lemmas: Wants_Lemmas

only_with_needed_lemmas :: proc(attempt: Attempt, formula: Term, begin: time.Tick) {
	wants_lemmas = {}
	milliseconds := 2 * u32(time.tick_since(begin) / time.Millisecond) + 20
	for j := 0; j < len(automatic_lemmas); {
		one := automatic_lemmas[j]
		if one.name != "" {
			ordered_remove(&automatic_lemmas, j)
			without, result := solve(formula, attempt.strategy, milliseconds, attempt.seed)
			delete_solver(without)
			if result == .L_FALSE do continue
			inject_at(&automatic_lemmas, j, one)
		}
		j += 1
	}
}

// With recursive functions Z3 sometimes finds something that isn't an example at all. So the check is tried again with these parameters.
is_example :: proc(solver: ^z3.Solver, check: Check) -> bool {
	if !uses_recursive_functions() || is_whole_example do return true
	model := model_of(solver)
	envs := [3][]Binding{verifier.entry, check.env if verifier.is_small else nil, check.round.env if verifier.is_small && check.round != nil else nil}
	known := true_formula
	for env in envs do for binding in env do for part in ([]Term{binding.value.ast, binding.value.len}) {
		value: Term
		if part != nil && z3.model_eval(z3_context, model, revealed(part), true, &value) do known = and(known, equal(part, value))
	}
	verifier.is_lean = false
	for strategy in ([]Strategy{.Unfold, .Recursive}) {
		again, result := solve(and(formula_for(check, strategy, is_for_example = true), known), strategy, FIRST_MILLISECONDS)
		delete_solver(again)
		if result == .L_FALSE do return false
	}
	return true
}

// Most of the time none of them can be wrong, and that is one question instead of many. Otherwise an example is often one for others too.
answer_together :: proc(attempt: Attempt, formulas: []Term, answers: []byte) {
	for {
		any := false_formula
		for formula, i in formulas do if answers[i] == 0 && !expects_no_proof(verifier.checks[attempt.checks[i]]) do any = or(any, formula)
		if any == false_formula do return
		solver, result := solve(any, attempt.strategy, attempt.milliseconds, attempt.seed)
		defer delete_solver(solver)
		if result == .L_FALSE {
			for &answer, i in answers do if answer == 0 && !expects_no_proof(verifier.checks[attempt.checks[i]]) do answer = PROVED
			return
		}
		if result != .L_TRUE || attempt.strategy in UNFOLDS || verifier.is_lean do return
		model := model_of(solver)
		found := false
		for formula, i in formulas do if answers[i] == 0 && !expects_no_proof(verifier.checks[attempt.checks[i]]) {
			value: Term
			if !z3.model_eval(z3_context, model, formula, true, &value) || z3.get_bool_value(z3_context, value) != .L_TRUE do continue
			answers[i] = HAS_EXAMPLE
			found = true
		}
		if !found do return
	}
}

UNFOLDS :: bit_set[Strategy]{.Unfold, .Smallest_Example, .Products, .Unfold_Hypothesis, .Unfold_With_Lemmas}

// What an induction says about everything smaller. An example doesn't have to fulfill that: if it isn't true there then the lemma is wrong too.
may_assume :: proc(check: Check, strategy := Strategy.Unfold, variant := 0, is_for_example := false) -> Term {
	induction := induction_of(check)
	if induction.by == nil || strategy == .Small_Examples do return true_formula
	one_less := induction.one_less if induction.one_less != nil else true_formula
	says := induction.open
	#partial switch strategy {
	case .Recursive, .Recursive_With_Facts: says = true_formula
	case .Unfold: says = induction.closed
	case .Products: says = one_less // and what find_instances() finds
	case .Unfold_With_Lemmas: if variant == WITH_ONE_LESS do says = one_less
	}
	return and(induction.depths, true_formula if is_for_example else says)
}

formula_for :: proc(check: Check, strategy: Strategy, variant := 0, is_for_example := false) -> (formula: Term) {
	formula = and(and(may_assume(check, strategy, variant, is_for_example), check.path), not(check.condition))
	swaps: Swaps
	for candidate, i in verifier.candidates do if i > 0 && !(verifier.wants_cores && candidate.is_used) do swap(&swaps, candidate.guard, true_formula if candidate.is_used else false_formula)
	if strategy == .Small_Examples do for fact in verifier.depth_facts do swap(&swaps, fact, true_formula)
	formula = swapped(formula, swaps)
	if strategy not_in UNFOLDS && uses_recursive_functions() do formula = with_real_functions(formula)
	return
}

// Which case comes first: the one that was needed for most conflicts, or the next one in the formula that matters at all? Neither is always the better
// one, so another try gets the other one of the two. With lemmas about nodes the second one comes first. Strict patterns are another way already.
decides_by_order :: proc(strategy: Strategy, seed: u32, is_strict: bool) -> bool {
	if is_strict do return false
	#partial switch strategy {
	case .Unfold, .Unfold_Hypothesis, .Products: return seed != 0
	case .Unfold_With_Lemmas: return (seed == 0) == (len(verifier.facts_about_heaps) > 0)
	}
	return false
}

solve :: proc(formula: Term, strategy: Strategy, milliseconds: u32, seed: u32 = 0, is_strict := false, keeps_questions := false) -> (solver: ^z3.Solver, result: z3.LBool) {
	is_unfolded := strategy in UNFOLDS
	verifier.strings.are_exact = !is_unfolded
	whole := formula
	if (verifier.compares_signed_words || len(verifier.signed_words) > 0) && (strategy == .Everything || strategy == .Recursive) && !verifier.is_lean && !verifier.wants_cores {
		if projected := word_order_formula(revealed(formula)); projected != nil {
			trial := z3.mk_solver(z3_context)
			z3.solver_inc_ref(z3_context, trial)
			z3.solver_set_params(z3_context, trial, make_settings({"timeout", u32(1000) if milliseconds == 0 else min(milliseconds, 150)}))
			// Collapse repeated comparisons and constant branches introduced
			// by the projection before starting nonlinear search.
			z3.solver_assert(z3_context, trial, simplified(projected))
			if options.log_z3 do fmt.eprintfln("(reset) ; signed word order\n%s(check-sat)", z3.solver_to_string(z3_context, trial))
			if check_in_time(trial, milliseconds) == .L_FALSE do return trial, .L_FALSE
			delete_solver(trial)
		}
	}
	formula := with_found_quotients(with_calculated_calls(with_known_variants(as_asserted(with_possible_parts(formula)))))
	is_weaker: bool
	formula = with_same_values(formula if verifier.is_lean else with_flat_quantifiers(formula))
	if !verifier.is_lean do formula, is_weaker = with_solved_questions(formula, keeps_questions = keeps_questions || seed % 3 == 1 || strategy == .Smallest_Example || strategy == .Small_Examples || strategy == .Examples_With_Facts)
	found_heaps: [dynamic]Heaps
	if is_unfolded && len(verifier.facts_about_heaps) > 0 {
		parts, questions := parts_and_questions(formula)
		names: Term
		found_heaps, names = find_heaps(parts[:])
		formula = and(names, with_older_heaps(formula, found_heaps[:], questions[:]))
	}
	is_about_products := verifier.has_reals && has_product(formula)
	if is_about_products do formula = with_equal_numbers(formula)
	by_order := decides_by_order(strategy, seed, is_strict)
	z3.global_param_set("smt.auto_config", "false" if by_order else "true") // Z3 only looks at these two when it makes a solver
	z3.global_param_set("smt.case_split", "3" if by_order else "1")
	solver = z3.mk_solver(z3_context) if strategy == .Everything || is_strict else z3.mk_simple_solver(z3_context)
	z3.solver_inc_ref(z3_context, solver)
	asked: Question
	// With 0 milliseconds the one that has started it says when it pauses. This limit is only for a signal that never comes: it is about the time on the
	// clock, which also goes on while this one is paused and others work.
	settings := make_settings()
	if milliseconds == 0 do add_settings(settings, {"timeout", u32(20 * LONG_MILLISECONDS)})
	if is_unfolded do add_settings(settings, {"smt.string_solver", "none"})
	if strategy != .Everything do add_settings(settings, {"smt.mbqi", strategy == .Examples_With_Facts})
	if is_weaker do add_settings(settings, ..NO_PRODUCTS)
	// Another try is only worth it if it is really another one: Z3 often finds in a second with the formula as it is what it doesn't find with
	// one that is easier to read, and the other way round.
	is_plain := seed != 0
	seed := seed + 100 * u32(options.seed)
	if seed != 0 do add_settings(settings, {"smt.random_seed", seed})
	z3.solver_set_params(z3_context, solver, settings)
	if strategy == .Small_Examples {
		delete_solver(solver)
		return solve_with_shapes(formula, milliseconds, settings)
	}
	for fact in facts_about_parts() do add_to_question(&asked, fact)
	for fact in verifier.facts_about_keys do add_to_question(&asked, fact)
	if len(verifier.memories.facts) > 0 do for part in subterms(formula) do if fact, is_known := verifier.memories.facts[part]; is_known do add_to_question(&asked, fact)
	about_calls := facts_about_calls()
	for fact in about_calls do add_to_question(&asked, fact)
	is_without_limits := strategy == .Everything && !contains_quantifier(formula) && len(about_calls) == 0
	if is_without_limits do formula = with_limits(formula, true)
	for limited in verifier.limited_types do if !is_without_limits || !has_choice(limited.type) do add_to_question(&asked, limited.fact)
	if is_about_products && is_unfolded {
		add_settings(settings, ..NO_PRODUCTS)
		add_settings(settings, {"smt.case_split", u32(2)})
		z3.solver_set_params(z3_context, solver, settings)
	}
	if strategy == .Products && !verifier.has_reals do return solver, impossible_by_cases(formula, milliseconds)
	if strategy == .Products {
		for part in with_products(formula) do add_to_question(&asked, part)
	} else do add_to_question(&asked, formula if is_plain else with_fewer_cases(formula))
	for mark in verifier.marks do add_to_question(&asked, mark)
	if verifier.wants_cores do for candidate, i in verifier.candidates do if i > 0 && candidate.is_used do add_to_question(&asked, candidate.guard, mark_of_candidate(i))
	if verifier.is_lean do for fact in verifier.hard_facts do add_to_question(&asked, fact)
	if is_plain && verifier.is_lean && is_unfolded && uses_recursive_functions() do for fact in verifier.product_facts do add_to_question(&asked, fact)
	if verifier.is_lean && len(verifier.questions) > 0 do for mark in factors_as_numbers(formula) do add_to_question(&asked, mark)
	if strategy == .Recursive_With_Facts || strategy == .Examples_With_Facts || strategy == .Unfold_With_Lemmas {
		for facts in verifier.facts do for fact in asserts_about(facts, strategy == .Unfold_With_Lemmas) do add_to_question(&asked, fact)
	}
	if strategy == .Unfold_With_Lemmas {
		if !is_following_steps || verifier.theorem.lemma != nil do for fact in slice.concatenate([][]Term{verifier.depth_facts[:], verifier.simple_cases[:]}) do add_to_question(&asked, fact)
		for lemma in automatic_lemmas do add_to_question(&asked, lemma.formula, lemma.mark)
	}
	if is_unfolded {
		for fact in facts_about_nodes(formula, !verifier.is_lean) do add_to_question(&asked, fact)
		for definition in verifier.definitions_of_preds do add_to_question(&asked, definition)
		for fact in facts_about_heaps(found_heaps[:]) do add_to_question(&asked, fact)
		for fact in verifier.facts_of_procedures do if may_rely_on(fact.theorem) do add_to_question(&asked, fact.fact)
	}
	else if uses_recursive_functions() do for fact in verifier.quantifiers_in_bodies do add_to_question(&asked, fact)
	for fact in facts_about_reals(formula) do add_to_question(&asked, fact)
	if is_proved_already(asked.facts[:]) do return solver, .L_FALSE
	if is_answered_already(asked.facts[:]) do return solver, .L_UNDEF
	assert_all(solver, asked)
	if options.log_z3 do fmt.eprintfln("(reset) ; %v, %d ms%s\n%s(check-sat)", strategy, milliseconds, question, z3.solver_to_string(z3_context, solver))
	result = check_in_time(solver, milliseconds, is_strict)
	if result == .L_FALSE do note_proof(asked.facts[:])
	if is_weaker && result != .L_FALSE && !is_out_of_time { // without the questions it is possible, so maybe Z3 has a better answer to one
		delete_solver(solver)
		return solve(whole, strategy, milliseconds, seed, is_strict, keeps_questions = true)
	}
	return solver, .L_UNDEF if is_weaker && result == .L_TRUE else result
}

time_of_question: time.Duration // when the first one of an attempt begins, for -record-training

check_in_time :: proc(solver: ^z3.Solver, milliseconds: u32, is_strict := false, patience: u32 = 0) -> z3.LBool {
	if time_of_question == 0 && options.record != "" do time_of_question = time_of_processor()
	is_out_of_time = false
	if milliseconds > 0 do start_timer(milliseconds, patience if patience > 0 else 2 * milliseconds if verifier.is_lean || is_strict else milliseconds / 4 + 50)
	sync.atomic_store(&running_solver, solver)
	defer {
		if milliseconds > 0 do stop_timer()
		sync.atomic_store(&running_solver, nil)
		for sync.atomic_load(&is_interrupting) {} // or the solver could be gone before that is over
	}
	return z3.solver_check(z3_context, solver)
}

is_out_of_time: bool

running_solver: ^z3.Solver
is_interrupting: bool

// A pred is only replaced by its body once. But for a node that is written out, like &List{x, nil}, for nil, and for the pointers that the
// code compares with nil or follows it can be done as often as it takes, because there are only so many of them. That is the idea of
// "natural proofs": a proof seldom needs more of a tree than the program looks at. So for these pred!closed is the same as pred!open.
facts_about_nodes :: proc(formula: Term, with_built: bool) -> []Term {
	Node :: struct {
		record: ^Record,
		ast: Term,
	}
	Search :: struct {
		nodes: [dynamic]Node,
		built: map[^Record]bool,
		seen: map[Term]bool,
	}
	find_nodes :: proc(search: ^Search, a: Term) -> (has_variable: bool) {
		if known, is_known := search.seen[a]; is_known do return known
		#partial switch ast_kind(a) {
		case .VAR_AST: return true
		case .QUANTIFIER_AST:
			search.seen[a] = true
			find_nodes(search, body_of(a))
			return true
		case .APP_AST:
			for part in arguments(a) do if find_nodes(search, part) do has_variable = true
			search.seen[a] = has_variable
			declaration := function_of(a)
			if has_variable {
				for record in verifier.records_in_order do if is_declared(record) && (record.make_pointer == declaration || slice.contains(record.makers, declaration)) do search.built[record] = true
				return
			}
			if is_operation(a, z3.OP_ITE) {
				search.seen[a] = true
				return true
			}
			for record in verifier.records_in_order do if is_declared(record) {
				is_read := record.is_nil == declaration || slice.contains(record.pointer_getters, declaration) || record.is_union && (slice.contains(record.getters, declaration) || slice.contains(record.testers, declaration))
				node := a if record.make_pointer == declaration || slice.contains(record.makers, declaration) else argument(a, 0) if is_read else nil
				if node == nil do continue
				add_once(&search.nodes, Node{record, node})
			}
		}
		return
	}
	search := Search{}
	inside := Search{}
	for definition in verifier.definitions_of_preds do find_nodes(&inside, definition)
	if with_built do search.built = inside.built
	find_nodes(&search, formula)
	for record in verifier.records_in_order do if record.make_nil != nil do append(&search.nodes, Node{record, apply(record.make_nil)})
	facts: [dynamic]Term
	add_fact :: proc(facts: ^[dynamic]Term, open, closed: ^z3.Func_Decl, position: int, node: Term, fields: []Term = nil) {
		args, variables: [dynamic]Term
		append(&variables, ..fields)
		for i in 0..<int(z3.get_domain_size(z3_context, open)) {
			append(&args, node if i == position else fresh_constant("a", z3.get_domain(z3_context, open, u32(i))))
			if i != position do append(&variables, args[i])
		}
		folded := apply(closed, ..args[:])
		fact := equal(folded, apply(open, ..args[:]))
		append(facts, fact if len(variables) == 0 else for_all(variables[:], {pattern(folded)}, fact))
	}
	add_facts :: proc(facts: ^[dynamic]Term, search: Search, record: ^Record, open, closed: ^z3.Func_Decl, position: int) {
		if record in search.built do for maker in (record.makers if record.is_union else []^z3.Func_Decl{record.make_pointer}) {
			fields := make([]Term, int(z3.get_domain_size(z3_context, maker)))
			for &field, i in fields do field = fresh_constant("field", z3.get_domain(z3_context, maker, u32(i)))
			add_fact(facts, open, closed, position, apply(maker, ..fields), fields)
		}
		for node in search.nodes do if node.record == record && len(facts) <= 200 do add_fact(facts, open, closed, position, node.ast)
	}
	// A tree is opened where the code is. A parameter that is the same for all of the tree would open all of it.
	for pred in verifier.preds do if pred.is_set && !pred.failed && pred.declaration != nil do for type, i in pred.param_types do if heap_pointer(type) && changes_on_the_way(pred, i) {
		for node in search.nodes do if node.record == type.record && len(facts) <= 200 do add_fact(&facts, pred.open_declaration, pred.closed_declaration, i, node.ast)
	}
	for pred in verifier.preds {
		if !pred.recursive || pred.is_set || pred.is_opaque || pred.failed || pred.declaration == nil || pred.can_stay do continue
		if type := pred.param_types[pred.shrinking]; is_inductive(type) do add_facts(&facts, search, type.record, pred.open_declaration, pred.closed_declaration, pred.shrinking)
	}
	for theorem in verifier.procs do if theorem.body_is_known && theorem.runs[theorem] && theorem.inlined.ast == nil && may_rely_on(theorem) {
		position := 0
		for param in theorem.params {
			if is_inductive(param.type) do add_facts(&facts, search, param.type.record, theorem.open_declaration, theorem.closed_declaration, position)
			position += 2 if param.type.kind == .Slice else 1
		}
	}
	append(&facts, ..facts_about_steps(formula))
	return facts[:]
}

// power(x, 2 * n) is opened twice, because the hypothesis of an induction is about power(x, 2 * (n - 1)), and fib(n + 2) three times. And
// power(x, 2) is x * x.
facts_about_steps :: proc(formula: Term) -> []Term {
	MOST :: 4
	steps_in :: proc(a: Term) -> (steps: i64) {
		a := simplified(a)
		parts := arguments(a) if is_operation(a, z3.OP_ADD) else {a}
		for part in parts do if n, is_known := known_number(part); is_known do steps += max(n, 0)
		else if is_operation(part, z3.OP_MUL) do if n, is_factor := known_number(argument(part, 0)); is_factor do steps += max(n - 1, 0)
		return steps
	}
	facts: [dynamic]Term
	for term in subterms(formula) do if is_application(term) && argument_count(term) > 0 && len(facts) < 20 {
		declaration := function_of(term)
		for pred in verifier.preds do if pred.recursive && !pred.is_opaque && pred.decreases != nil && (declaration == pred.open_declaration || declaration == pred.closed_declaration) {
			if pred.param_types[pred.shrinking].kind != .Int || first(pred.decreases).type != .Ident do continue
			args := arguments(term)
			n := args[pred.shrinking]
			if is_number(n) && slice.all_of_proc(args, is_number) do continue // samples.odin knows what that is
			for i in 1..=min(steps_in(n), MOST) {
				args[pred.shrinking] = simplified(sub(n, int_const(i)))
				add_once(&facts, equal(apply(pred.closed_declaration, ..args), apply(pred.open_declaration, ..args)))
			}
		}
	}
	return facts[:]
}
