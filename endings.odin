package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "core:time"

/*
Why does a loop end, and why does a recursion? Something has to get smaller in every round, and that is guessed too if no 'decreases' says it: what
the condition compares gets closer, a number gets smaller, or there is one node less.
*/

Ending :: struct {
	measures: [dynamic]Measure,
}

Measure :: struct {
	candidate: int,
	role: string, // what it is in all procedures of a circle
	list: ^Ast_Node,
	before: []Term,
	calls: [dynamic]Call_Of_Other,
}

Call_Of_Other :: struct {
	callee: string,
	smaller, no_larger: int, // the candidates that say so
}

// Like body := run(now); now = body.variables. Then it isn't a walk like m = m.next, or n := m.next; m = n
comes_from_call :: proc(body: ^ast.Node, name: string) -> bool {
	source_of :: proc(expression: ^ast.Expr) -> ^ast.Expr {
		source := strip_parens(expression)
		for {
			selector := source.derived_expr.(^ast.Selector_Expr) or_break
			source = strip_parens(selector.expr)
		}
		return source
	}
	from_call: map[string]bool
	for declaration in find_all(body, ^ast.Value_Decl) do for value in declaration.values {
		if _, is_call := source_of(value).derived_expr.(^ast.Call_Expr); is_call do for declared in declaration.names do from_call[plain_name(declared)] = true
	}
	for assignment in find_all(body, ^ast.Assign_Stmt) do for target, i in assignment.lhs {
		if plain_name(target) == name && i < len(assignment.rhs) && from_call[plain_name(source_of(assignment.rhs[i]))] do return true
	}
	return false
}

add_measure :: proc(ending: ^Ending, line: int, text: string, list: ..^Ast_Node) {
	append(&ending.measures, Measure{candidate = add_candidate(text, line, true), list = make_node(.List, line, "decreases", ..list)})
}

difference :: proc(a, b: ^Ast_Node) -> ^Ast_Node {
	return join_nodes(.Minus, make_node(.Func, a.line, "Zahl", a), make_node(.Func, b.line, "Zahl", b))
}

// What the condition compares: with a < b, b - a could get smaller, and with p != nil the length of p.
ending_of_loop :: proc(loop: Loop, changes: Changes, state: ^State, invariants: []Clause) -> ^Ending {
	ending := new(Ending)
	line := loop.statement.pos.line
	measure_of :: proc(state: ^State, line: int, low, high: ^ast.Expr, more: string) -> ^Ast_Node {
		return clause_from(state, line, code_of(high) if plain_name(low) == "nil" else fmt.tprintf("Zahl(%s) - Zahl(%s)%s", code_of(high), code_of(low), more))
	}
	add :: proc(ending: ^Ending, state: ^State, line: int, low, high: ^ast.Expr, more: string) {
		if measure := measure_of(state, line, low, high, more); measure != nil do add_measure(ending, line, "its condition gets nearer to false", measure)
	}
	if loop.condition != nil {
		sum: ^Ast_Node
		comparisons := comparisons_in(loop.condition)
		for one in comparisons do if measure := measure_of(state, line, one.low, one.high, " + 1" if one.is_included else ""); measure != nil do sum = join_nodes(.Plus, sum, measure) if sum != nil else measure
		if len(comparisons) > 1 && sum != nil do add_measure(ending, line, "its conditions together get nearer to false", sum)
	}
	if loop.condition != nil do for part in conjuncts_of(loop.condition) {
		for one in comparisons_in(part) do add(ending, state, line, one.low, one.high, " + 1" if one.is_included else "")
		// for b <= x do a, b = b, a + b: b can stay the same for one round, but not a and b.
		for one in comparisons_in(part) do if changes.names[plain_name(one.low)] && len(changes.names) <= 4 do for name in changes.names do if name != plain_name(one.low) {
			high, low := code_of(one.high), code_of(one.low)
			if measure := clause_from(state, line, fmt.tprintf("2 * Zahl(%s) - Zahl(%s) - Zahl(%s)", high, low, name)); measure != nil do add_measure(ending, line, fmt.tprintf("%s and %s together get nearer to %s,", low, name, high), measure)
		}
		if e, is_binary := strip_parens(part).derived_expr.(^ast.Binary_Expr); is_binary && e.op.kind == .Not_Eq {
			add(ending, state, line, e.right, e.left, "")
			if plain_name(e.right) != "" && plain_name(e.right) != "nil" do add(ending, state, line, e.left, e.right, "")
			// for y != 0 { ... y /= 2 }
			if number := clause_from(state, line, fmt.tprintf("abs(Zahl(%s))", code_of(e.left))); code_of(e.right) == "0" && number != nil do add_measure(ending, line, "its condition gets nearer to false", number)
		}
		// for is_more(a, i) with 'ensures result == (i < len(a))'
		if meaning := meaning_of_call(state, line, part); meaning != nil do for node in nodes_in_clause(meaning) do #partial switch node.id {
		case .Less, .Leq: add_measure(ending, line, "its condition gets nearer to false", difference(last(node), first(node)))
		case .Gtr, .Geq:  add_measure(ending, line, "its condition gets nearer to false", difference(first(node), last(node)))
		case .Neq:        add_measure(ending, line, "its condition gets nearer to false", first(node))
		}
		either := parts_joined_by(.Cmp_Or, part)
		list: [dynamic]^Ast_Node
		for one in either do if comparisons := comparisons_in(one); len(comparisons) == 1 {
			if measure := measure_of(state, line, comparisons[0].low, comparisons[0].high, " + 1" if comparisons[0].is_included else ""); measure != nil do append(&list, measure)
		}
		if len(either) < 2 || len(list) != len(either) do continue
		add_measure(ending, line, "its conditions get nearer to false, the first one most of all,", ..slice.clone(list[:]))
		slice.reverse(list[:])
		add_measure(ending, line, "its conditions get nearer to false, the last one most of all,", ..list[:])
	}
	else do for condition in ways_out(loop) do for one in comparisons_in(condition) do add(ending, state, line, one.high, one.low, "" if one.is_included else " + 1")
	for name in changes.names do if step := same_step_of(loop, name, changes); strings.has_prefix(step, "-") {
		if measure := clause_from(state, line, fmt.tprintf("Zahl(%s)", name)); measure != nil do add_measure(ending, line, fmt.tprintf("%s gets smaller in every round,", name), measure)
	}
	// for a[n] == x do n += 1 comes to an end where a does.
	if condition := clause_from(state, line, code_of(loop.condition)) if loop.condition != nil else nil; condition != nil do rewritten(condition, ending, proc(ending: ^Ending, node: ^Ast_Node) -> bool {
		if node.type != .Index do return false
		length := make_node(.Func, node.line, "len", first(node))
		add_measure(ending, node.line, fmt.tprintf("%s gets nearer to the end", text_of_node(node)), difference(length, last(node)))
		add_measure(ending, node.line, fmt.tprintf("%s gets nearer to the beginning", text_of_node(node)), last(node))
		return true
	})
	// for x != nil do x = x.left: with a 'requires is_tree(root)' no node of the tree is above itself.
	for set in known_sets(verifier.theorem) do for argument, i in set.children do if argument.type == .Ident || argument.type == .Field do for name in changes.names {
		variable := lookup(state.env[:], name)
		if variable == nil || variable.ghost_type != nil || variable.value.type == nil || variable.value.kind != .Pointer do continue
		measure := copy_node(set)
		measure.children[i] = make_node(.Ident, line, name)
		add_measure(ending, line, fmt.tprintf("%s needs fewer steps,", text_of_node(measure)), measure)
		pred := set.meanings[0]
		has_limits := false
		for _, j in set.children do has_limits ||= j != i && changes_on_the_way(pred, j)
		if !has_limits || !is_into_heap(pred, i) || !changes_on_the_way(pred, i) do continue
		least := copy_node(measure)
		least.traversal_flags += {.Least}
		add_measure(ending, line, fmt.tprintf("%s with any limits needs fewer steps,", text_of_node(measure)), least)
	}
	for set in sets_in(invariants, .Invariant) do for name in changes.names do if mentions(set, name) {
		add_measure(ending, line, fmt.tprintf("%s needs fewer steps,", text_of_node(set)), set)
		break
	}
	return ending
}

known_sets :: proc(theorem: ^Theorem) -> []^Ast_Node { return sets_in(theorem.spec.clauses[:], .Requires) }

// What is in a recursive set got there in a number of steps, and what it got there by needs fewer of them.
sets_in :: proc(clauses: []Clause, type: Clause_Type) -> []^Ast_Node {
	sets: [dynamic]^Ast_Node
	for clause in clauses do if clause.type == type do for node in conjuncts_of_node(clause.prop) {
		if node.type == .Func && len(node.meanings) == 1 && node.meanings[0].is_set do append(&sets, node)
	}
	return sets[:]
}

meaning_of_call :: proc(state: ^State, line: int, condition: ^ast.Expr) -> ^Ast_Node {
	call, is_call := strip_parens(condition).derived_expr.(^ast.Call_Expr)
	callee := find_procedure(plain_name(call.expr)) if is_call else nil
	if callee == nil || !callee.supported || len(callee.params) != len(call.args) do return nil
	names, arguments := make([]string, len(call.args)), make([]^Ast_Node, len(call.args))
	for arg, i in call.args do names[i], arguments[i] = callee.params[i].name, clause_from(state, line, code_of(arg))
	if slice.contains(arguments, nil) do return nil
	for clause in callee.spec.clauses do if clause.type == .Ensures && clause.prop.id == .Eq && (first(clause.prop).text == "result" || first(clause.prop).text == callee.result.name) {
		return with_arguments(last(clause.prop), &Pred{params = slice.clone_to_dynamic(names)}, arguments)
	}
	return nil
}

// for { ... if i >= j do break ... } only goes on while i < j
ways_out :: proc(loop: Loop) -> []^ast.Expr {
	conditions: [dynamic]^ast.Expr
	if body, is_block := loop.body.derived_stmt.(^ast.Block_Stmt); is_block do for statement in body.stmts {
		condition := statement.derived_stmt.(^ast.If_Stmt) or_continue
		if condition.init == nil && condition.else_stmt == nil && leaves_loop(condition.body) do append(&conditions, condition.cond)
	}
	return conditions[:]
}

leaves_loop :: proc(statement: ^ast.Stmt) -> bool {
	#partial switch s in statement.derived_stmt {
	case ^ast.Block_Stmt: return len(s.stmts) > 0 && leaves_loop(s.stmts[len(s.stmts)-1])
	case ^ast.Return_Stmt: return true
	case ^ast.Branch_Stmt: return s.tok.kind == .Break && s.label == nil
	}
	return false
}

/*
Procedures that call each other in a circle: each one is proved alone, so it can only say what its own calls do to a measure. The circle comes to
an end if one measure never gets larger, and gets smaller somewhere on every way around. Like in a parser, where only the call for what is
inside of the brackets has less text left.
*/
Way_To_End :: struct {
	measure:           string,
	smaller, no_larger: []string, // the procedures that are called with less, and with not more
}

circle_of :: proc(theorem: ^Theorem) -> []^Theorem {
	circle: [dynamic]^Theorem
	if theorem.lemma == nil do for other in verifier.procs do if theorem.runs[other] && other.runs[theorem] do append(&circle, other)
	return circle[:]
}

has_decreases :: proc(theorem: ^Theorem) -> bool { for clause in theorem.spec.clauses do if clause.type == .Decreases do return true; return false }

may_not_terminate :: proc(theorem: ^Theorem) -> bool {
	if theorem.may_not_end do return true
	circle := circle_of(theorem)
	if len(circle) < 2 do return false
	if slice.any_of_proc(circle, has_decreases) do return !has_decreases(theorem) // that is checked at every call
	names := make([]string, len(circle))
	for member, i in circle do names[i] = member.key
	search: for way in theorem.endings {
		open := make([]bool, len(circle)) // from here there may be a way around without anything that gets smaller
		slice.fill(open, true)
		for changed := true; changed; {
			changed = false
			for member, i in circle do if open[i] {
				same: ^Way_To_End
				for &other in member.endings do if other.measure == way.measure do same = &other
				if same == nil do continue search
				is_open := false
				for name in same.no_larger do if at, is_found := slice.linear_search(names, name); is_found do is_open ||= open[at]
				if !is_open do open[i], changed = false, true
			}
		}
		if !slice.contains(open, true) do return false
	}
	return true
}

// Every number in the parameters, every difference of two of them, the distance to a limit in a requires, every pointer and every length.
// Of two pointers or lengths the first one can also stay the same while the second one goes on. The fields of a small struct count too.
ending_of_recursion :: proc(theorem: ^Theorem) -> ^Ending {
	Place :: struct {
		node:        ^Ast_Node,
		type:        ^Type,
		role, owner: string,
	}
	size :: proc(x: Place) -> ^Ast_Node {
		if is_inductive(x.type) do return x.node
		return make_node(.Func, x.node.line, "len", x.node) if x.type.kind == .Slice || x.type.kind == .String else nil
	}
	add :: proc(ending: ^Ending, line: int, role: string, list: ..^Ast_Node) {
		text := make([]string, len(list))
		for node, i in list do text[i] = text_of_node(node)
		add_measure(ending, line, fmt.tprintf("decreases %s", strings.join(text, ", ")), ..list)
		ending.measures[len(ending.measures)-1].role = role
	}
	ending, line := new(Ending), theorem.line
	circle := circle_of(theorem)
	places: [dynamic]Place
	for x in theorem.params {
		whole := make_node(.Ident, line, x.name)
		append(&places, Place{whole, x.type, role_of(circle, theorem, x), ""})
		if x.type.kind != .Record || x.type.record.is_map || len(x.type.record.fields) > 6 do continue
		for field in x.type.record.fields do append(&places, Place{make_node(.Field, line, field.name, whole), field.type, fmt.tprintf("%s.%s", role_of(circle, theorem, x), field.name), x.name})
	}
	for x, i in places {
		if x.type.kind == .Int do add(ending, line, x.role, x.node)
		if x.type.kind == .Int do for y, j in places do if y.type.kind == .Int && i != j && x.owner == y.owner {
			add(ending, line, fmt.tprintf("%s - %s", x.role, y.role), difference(x.node, y.node))
		}
		if first := size(x); first != nil {
			add(ending, line, x.role, first)
			for y, j in places do if second := size(y); second != nil && i != j && x.owner == y.owner do add(ending, line, fmt.tprintf("%s, %s", x.role, y.role), first, second)
		}
	}
	for clause in theorem.spec.clauses do if clause.type == .Requires do for node in conjuncts_of_node(clause.prop) do if node.id == .Leq || node.id == .Less {
		role := text_of_node(node)
		add_measure(ending, line, fmt.tprintf("decreases the distance in the requires '%s'", role), difference(node.children[1], first(node)))
		for x in theorem.params do if mentions(node, x.name) do role = fmt.tprintf("%s, %s", role, role_of(circle, theorem, x))
		ending.measures[len(ending.measures)-1].role = role
	}
	for set in known_sets(theorem) {
		role := text_of_node(set)
		add_measure(ending, line, fmt.tprintf("decreases %s", role), set)
		for x in theorem.params do if mentions(set, x.name) do role = fmt.tprintf("%s, %s", role, role_of(circle, theorem, x))
		ending.measures[len(ending.measures)-1].role = role
	}
	return ending
}

// Which parameters are the same thing in all procedures of a circle: the ones with the same name, otherwise the first int, the second int, the
// first tree... A tree can have other trees in it, so it doesn't matter of which type they are.
role_of :: proc(circle: []^Theorem, theorem: ^Theorem, param: Param) -> string {
	is_everywhere := true
	for member in circle {
		has_it := false
		for other in member.params do has_it ||= other.name == param.name && measured_as(other.type) == measured_as(param.type)
		is_everywhere &&= has_it
	}
	if is_everywhere do return param.name
	position := 0
	for other in theorem.params {
		if other.name == param.name do break
		if measured_as(other.type) == measured_as(param.type) do position += 1
	}
	return fmt.tprintf("%s#%d", measured_as(param.type), position)
}

measured_as :: proc(type: ^Type) -> string {
	#partial switch type.kind {
	case .Pointer, .Union: return "tree"
	case .Slice:           return "slice"
	case .Int:             return "int"
	}
	return text_of_type(type)
}

// The arguments of a call under the names that they have in this procedure
arguments_by_role :: proc(callee: ^Theorem, arguments: []Binding) -> []Binding {
	theorem := verifier.theorem
	if callee == theorem do return arguments
	circle := circle_of(theorem)
	env: [dynamic]Binding
	for x in theorem.params do for y, i in callee.params do if role_of(circle, theorem, x) == role_of(circle, callee, y) {
		append(&env, Binding{name = x.name, value = arguments[i].value})
	}
	return env[:]
}

value_of_measure :: proc(measure: Measure, env: []Binding) -> []Term {
	be_quiet()
	scope := Scope{theorem = verifier.theorem, env = env, old = verifier.entry}
	return evaluate_measure(measure.list, &scope) or_else nil
}

start_ending :: proc(ending: ^Ending, env: []Binding) { for &measure in ending.measures do measure.before = value_of_measure(measure, env) }

check_endings :: proc(state: ^State, ending: ^Ending, env: []Binding, callee: ^Theorem = nil) {
	path := state.path
	defer state.path = path
	for &measure in ending.measures {
		now := value_of_measure(measure, env)
		for fact in verifier.depth_facts do assume(state, fact)
		is_known := len(now) > 0 && len(measure.before) > 0
		smaller := is_smaller(now, measure.before) if is_known else false_formula
		if callee == nil || callee == verifier.theorem {
			add_candidate_check(state, measure.candidate, smaller, .Smaller)
			continue
		}
		call: ^Call_Of_Other
		for &other in measure.calls do if other.callee == callee.key do call = &other
		if call == nil {
			line, text := verifier.candidates[measure.candidate].line, verifier.candidates[measure.candidate].text
			append(&measure.calls, Call_Of_Other{callee.key, add_candidate(text, line, true), add_candidate(text, line, true)})
			call = &measure.calls[len(measure.calls)-1]
		}
		is_same := true_formula if is_known else false_formula
		if is_known do for _, i in now do is_same = and(is_same, equal(now[i], measure.before[i]))
		add_candidate_check(state, call.smaller, smaller, .Smaller)
		add_candidate_check(state, call.no_larger, or(smaller, is_same), .No_Larger)
	}
}

find_endings :: proc(states: []Check_State, work: ^time.Duration) {
	positions, open: [dynamic]int
	for check, i in verifier.checks do if check.candidate > 0 && verifier.candidates[check.candidate].is_measure do append(&positions, i)
	if len(verifier.endings) == 0 do return
	is_good := make([]bool, len(verifier.candidates) + 1)
	all_end :: proc(states: []Check_State, positions: []int, is_good: []bool) -> bool {
		slice.fill(is_good, true)
		for i in positions do if .Proved not_in states[i].flags do is_good[verifier.checks[i].candidate] = false
		for ending in verifier.endings {
			ends := false
			ways: [dynamic]Way_To_End
			for measure in ending.measures do if is_good[measure.candidate] && (!ends || len(measure.calls) > 0) {
				smaller, no_larger: [dynamic]string
				for call in measure.calls do if is_good[call.smaller] do append(&smaller, call.callee)
				else if is_good[call.no_larger] do append(&no_larger, call.callee)
				if len(smaller) + len(no_larger) < len(measure.calls) do continue
				ends = true
				append(&ways, Way_To_End{measure.role, smaller[:], no_larger[:]})
				if measure.candidate > 0 do verifier.candidates[measure.candidate].is_used = true
			}
			if !ends do return false
			if ending == verifier.ending do verifier.theorem.endings = ways[:]
		}
		return true
	}
	if attempts, _ := attempts_as_before(states, positions[:]); len(attempts) > 0 {
		decide(states, positions[:], .As_Before, work, attempts)
		if all_end(states, positions[:], is_good) do return
	}
	had_guesses := false
	for candidate in verifier.candidates do had_guesses ||= candidate.is_guess && candidate.is_used
	for try in 0..<2 {
		clear(&open)
		for i in positions do if .Proved not_in states[i].flags {
			states[i] = {}
			append(&open, i)
		}
		decide(states, open[:], .Short, work)
		verifier.theorem.may_not_end = !all_end(states, positions[:], is_good)
		// The rest was proved without any guesses, so maybe they are only needed for this.
		if !verifier.theorem.may_not_end || try > 0 || had_guesses do break
		if !use_candidates(states, work) do break
	}
}
