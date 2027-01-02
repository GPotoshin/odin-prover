package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "z3"

/*
PROCEDURES AS VALUES

	sort_by :: proc(data: $T/[]$E, less: proc(i, j: E) -> bool)
	Order :: struct { less: proc(a, b: int) -> bool, name: string }

For Z3 it is a number, 0 for nil, so everything that can hold a number can hold a procedure. A known one can only be a value if clauses
could use it too and if it has no requires. So it always returns, returns the same for the same arguments and changes nothing. That is what
'is_pure' says, and then call!T(number, arguments...) is what it returns. One that gets a pointer can do anything with what is behind it. It
can always be a value, but it can only be called where it is known which one it is, and then that is a call like any other.
A func or a pred of the clauses can be one too: twice(shift, x). And so can one without a name that uses what is around it:

	tends_to(func(n: Nat) -> Real { x / (n + 1) }, 0)

That is a number for each x. So whatever its body needs is an argument of it, as in func!3(x), also if x is a variable of a forall.

An unknown one comes from a caller, and not every caller is verified. So what is assumed about it has to be in the clauses:

	ensures result == f(x)      only makes sense for a function. So whoever calls f in a clause also says that it is there and is pure.
	requires is_pure(f)         says it without a call

Every call of the theorem has to show that. Without such a clause an unknown one returns something else each time. If it gets a slice, also
in a struct, then it can't be called. Otherwise the result has a condition: "if 'f' ends and changes nothing". If the body does nothing but
call f then f is never nil, and that is a condition too. If it looks for nil, or keeps f somewhere, then f can be nil.

POLYMORPHIC PROCEDURES

One like that is proved once, for an E that nothing is known about. A call has its own instance of it. If a proof is only about some
types then the clause 'where' says which ones, as in Odin:

	where P == proc(i, j: E) -> bool, KIND == .Less
*/

MAX_PARAMS :: 4

read_procedure_type :: proc(type: ^ast.Proc_Type) -> ^Type {
	if type.diverging do return unique_type({kind = .Procedure, never_returns = true}) // nobody sees what it does, so its parameters don't matter
	made := Type{kind = .Procedure}
	was := verifier.is_about_a_call
	verifier.is_about_a_call = true
	defer verifier.is_about_a_call = was
	// The arena takes a copy, so what is built here can be on the stack.
	given: [MAX_PARAMS]^Type
	if type.params != nil do for field in type.params.list do for _ in 0..<max(len(field.names), 1) {
		if made.length == MAX_PARAMS do return nil
		parameter := read_type(field.type, field.pos) or_else nil
		if parameter == nil do return nil
		given[made.length] = parameter
		made.length += 1
	}
	made.params = given[:made.length]
	if type.results == nil do return unique_type(made)
	if len(type.results.list) != 1 || len(type.results.list[0].names) > 1 do return nil
	made.element = read_type(type.results.list[0].type, type.pos) or_else nil
	if made.element == nil || made.element.kind == .Slice do return nil
	return unique_type(made)
}

is_about_values :: proc(type: ^Type) -> bool {
	for param in type.params[:type.length] do if param.kind == .Pointer || param.kind == .Map || param.is_dynamic do return false
	return true
}

// Can it write to something that whoever calls it has too?
can_write :: proc(type: ^Type) -> bool {
	for param in type.params[:type.length] do if has_inside(param, {.Slice, .Pointer, .Map}) do return true
	return false
}

gets_a_pointer :: proc(lit: ^ast.Proc_Lit) -> bool {
	if lit.type.params != nil do for field in lit.type.params.list {
		type := field.type
		for name := plain_name(type) if type != nil else ""; name != "" && find_declaration(name) != nil; name = plain_name(type) do type = find_declaration(name)
		if type != nil do #partial switch _ in type.derived_expr { case ^ast.Pointer_Type, ^ast.Dynamic_Array_Type, ^ast.Map_Type: return true }
	}
	return false
}

ARROW :: "->"

// The first argument of x->f(y), when it is known what f wants
with_self :: proc(call: ^ast.Call_Expr, procedure: Value, state: ^State) -> ^ast.Call_Expr {
	if len(call.args) == 0 || procedure.length == 0 do return call
	self, is_self := call.args[0].derived_expr.(^ast.Unary_Expr)
	if !is_self || self.op.text != ARROW do return call
	be_quiet()
	own := State{path = state.path, env = state.env}
	x, ok := evaluate(self.expr, &own)
	if ok && x.kind != .Pointer && procedure.params[0].kind == .Pointer do return call
	plain := new_clone(call^)
	plain.derived, plain.derived_expr = plain, plain
	plain.args = slice.concatenate([][]^ast.Expr{{self.expr}, call.args[1:]})
	return plain
}

// 'why' it can't be one is empty if that is for the types of its parameters.
procedure_value :: proc(theorem: ^Theorem) -> (value: Value, why: string, ok: bool) {
	if !theorem.supported || theorem.lit.type.generic do return
	value.type = read_procedure_type(theorem.lit.type)
	if value.type == nil do return
	if is_about_values(value.type) do switch {
	case has_requires(theorem):                                    why = "it has a requires"
	case value.type.never_returns:
	case theorem.why_not != "":                                    why = theorem.why_not
	case theorem == verifier.theorem:                              why = "it is the one that is being proved"
	case theorem.declaration == nil || !may_rely_on(theorem):      why = "it relies on what is being proved"
	}
	if why != "" do return
	value.ast = number_of_procedure({theorem = theorem, type = value.type, name = theorem.name})
	return value, "", true
}

number_of_procedure :: proc(one: Known_Procedure) -> Term {
	number := 0
	for number < len(verifier.values) && !is_same_procedure(verifier.values[number], one) do number += 1
	if number == len(verifier.values) do append(&verifier.values, one)
	return int_const(i64(number + 1))
}

is_same_procedure :: proc(a, b: Known_Procedure) -> bool {
	return a.theorem == b.theorem && a.pred == b.pred && a.body == b.body && (a.body == nil || a.type == b.type && a.given == b.given && slice.equal(a.places, b.places))
}

// It always returns the same and has no effects. But in its own definition it isn't defined yet, also if only somebody else would call it there.
pred_as_value :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	pred, why := node.meanings[0], ""
	switch {
	case len(node.meanings) > 1:                                             why = "there are several with this name"
	case scope.pred != nil && slice.contains(pred.group[:], scope.pred):     why = "it is used in its own definition"
	case pred.is_polymorphic:                                                why = "the types of its parameters depend on who calls it"
	case pred.requires != nil:                                               why = "it has a requires"
	case len(pred.columns) > 0:                                              why = "it is about the heap"
	case len(pred.lengths) > 0:                                              why = "it gets a slice and calls itself"
	}
	if why != "" do return {}, clause_error(node, "'%s' can't be given away as a procedure, because %s", name_in_file(pred.name), why)
	result := pred.result if pred.result.name != "" else {name = "bool"}
	value.type = named_type(pred.place, {name = "proc", is_procedure = true, arguments = slice.concatenate([][]Type_Name{pred.types[:], {result}})}, allow_slice = true) or_return
	value.ast = number_of_procedure({pred = pred, type = value.type, name = pred.name})
	return value, true
}

// For the runs, where no other theorem is asked for. One that changes what it gets is an input too, if the clauses don't call it.
can_be_a_value :: proc(theorem: ^Theorem) -> (can_be, is_pure: bool) {
	if theorem.lemma != nil || !theorem.supported || !theorem.in_clauses || theorem.spec.broken || theorem.is_outdated || theorem.may_be_stopped || has_requires(theorem) || theorem.lit.type.generic do return
	is_pure = theorem.why_not == ""
	return is_pure || len(theorem.changed) > 0, is_pure
}

// A run also looks at the clauses on its way. If one of them called a procedure that changes something then the code would go on with that.
needs_pure_ones :: proc(theorem: ^Theorem) -> bool {
	if theorem.lemma != nil do return true
	calls_one :: proc(theorem: ^Theorem) -> bool {
		if theorem.lemma != nil do return false
		for param in theorem.params do if param.type != nil && has_type_invariant(param.type) do return true
		called: [dynamic]^Ast_Node
		for clause in clauses_of(theorem) do called_in(clause.prop, &called)
		for one in called do if one.type != .Ident || is_declared_in(theorem, one.text) do return true
		return false
	}
	for used in theorem.runs do if calls_one(used) do return true
	return calls_one(theorem)
}

// func(n: Nat) -> Real { ... }. With the same body and the same things around it, it is the same one.
evaluate_function :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	if scope.pred != nil do for part in nodes_in(last(node)) do for member in scope.pred.group do if uses_pred(part, member) {
		return {}, clause_error(node, "'%s' can't use itself inside of a func without a name", name_in_file(scope.pred.name))
	}
	types := make([]Type_Name, len(node.children))
	for var, i in variables_of(node) do types[i] = var.type_name
	types[len(types)-1] = node.type_name
	value.type = named_type(node, {name = "proc", is_procedure = true, arguments = types}, allow_slice = true) or_return
	given, consts, fits := any_arguments(value.type)
	depth, first := len(scope.bound), len(verifier.applied)
	for var, i in variables_of(node) do append(&scope.bound, Binding{name = var.text, value = given[i]})
	known := scope.known
	scope.known = also_known(scope, fits)
	defer { scope.known = known; resize(&scope.bound, depth); resize(&verifier.applied, first) }
	returned := evaluate_node(last(node), scope) or_return
	returned = as_result(returned, &Pred{name = "func", place = node, result = node.type_name}, last(node)) or_return
	if returned.type == nil || returned.kind == .Bool && value.type.element.kind != .Bool do return {}, clause_error(node, "this func doesn't return %s", text_of_type(value.type.element))

	around := constants_around(returned.ast, consts)
	from := slice.concatenate([][]Term{consts, around})
	one := Known_Procedure{type = value.type, name = "func", given = len(consts), places = make([]Term, len(from))}
	for term, i in from do one.places[i] = z3.mk_const(z3_context, symbol(fmt.tprintf("place!%d", i)), sort_in(term))
	one.body = replaced(returned.ast, from, one.places)
	for term in verifier.applied[first:] do append(&one.applied, replaced(term, from, one.places))
	number := number_of_procedure(one)
	value.ast = number if len(around) == 0 else apply(function_with_number(known_number(number) or_else 0, one), ..around)
	return value, true
}

function_with_number :: proc(number: i64, one: Known_Procedure) -> ^z3.Func_Decl {
	sorts := make([]^z3.Sort, len(one.places) - one.given)
	for &sort, i in sorts do sort = sort_in(one.places[one.given + i])
	return function(fmt.tprintf("func!%d", number), sorts, int_sort)
}

// All that a formula is about, and that isn't one of these. Also what is only inside of a quantifier
constants_around :: proc(term: Term, but: []Term) -> []Term {
	Search :: struct { found: [dynamic]Term, seen: map[Term]bool, but: []Term }
	look :: proc(search: ^Search, term: Term) {
		if search.seen[term] do return
		search.seen[term] = true
		if ast_kind(term) == .QUANTIFIER_AST do look(search, z3.get_quantifier_body(z3_context, term))
		if !is_application(term) do return
		if argument_count(term) == 0 && function_kind(function_of(term)) == z3.OP_UNINTERPRETED && !slice.contains(search.but, term) do append(&search.found, term)
		for i in 0..<argument_count(term) do look(search, argument(term, i))
	}
	search := Search{but = but}
	look(&search, term)
	return search.found[:]
}

// One of each type, the constants in them, and what is known about these
any_arguments :: proc(type: ^Type) -> (args: []Value, consts: []Term, fits: Term) {
	args = make([]Value, type.length)
	found: [dynamic]Term
	fits = true_formula
	for param, i in type.params[:type.length] {
		args[i] = variable_value(param, fresh_constant("argument", sort_of(param)))
		append(&found, args[i].ast)
		fits = and(fits, fits_type(param, args[i].ast))
		if param.kind != .Slice do continue
		args[i].len = fresh_constant("length", int_sort)
		append(&found, args[i].len)
		fits = and(fits, is_length(args[i].len))
	}
	return args, found[:], fits
}

Known_Procedure :: struct {
	theorem: ^Theorem, // or
	pred: ^Pred, // or
	body: Term, // of a func without a name. 'places' stand for its parameters in there, and then for what is around it
	places: []Term,
	given: int, // so many of them are parameters
	applied: [dynamic]Term, // for the patterns
	name: string,
	type: ^Type,
	returns: Term, // call!T(number, arguments...) is what the procedure returns
}

known_value :: proc(value: Value) -> ^Known_Procedure {
	number := known_number(value.ast) or_else 0
	if number == 0 && value.ast != nil && is_application(value.ast) && argument_count(value.ast) > 0 do for &one, i in verifier.values {
		if len(one.places) > one.given && function_of(value.ast) == function_with_number(i64(i + 1), one) do return &one
	}
	return &verifier.values[number - 1] if 0 < number && number <= i64(len(verifier.values)) else nil
}

known_procedure :: proc(value: Value) -> ^Theorem { known := known_value(value); return known.theorem if known != nil else nil }

is_a_procedure :: proc(value: Value) -> Term { return not(equal(value.ast, int_const(0))) }

is_pure :: proc(value: Value) -> Term {
	is_known :: proc(a: Term) -> bool { // also for an array of them
		if _, is_number := known_number(a); is_number || slice.contains(verifier.pure[:], a) do return true
		switch {
		case is_operation(a, z3.OP_ITE):         return is_known(argument(a, 1)) && is_known(argument(a, 2))
		case is_operation(a, z3.OP_STORE):       return is_known(argument(a, 0)) && is_known(argument(a, argument_count(a) - 1))
		case is_operation(a, z3.OP_SELECT):      return is_known(argument(a, 0))
		case is_operation(a, z3.OP_CONST_ARRAY): return is_known(argument(a, 0))
		}
		return false
	}
	if is_about_values(value.type) && is_known(value.ast) || known_value(value) != nil && known_value(value).body != nil do return true_formula
	verifier.asks_if_pure = true
	return apply(function("pure!", {int_sort}, bool_sort), value.ast)
}

assume_pure :: proc(functions: []Value) { for one in functions do add_once(&verifier.pure, one.ast) }

must_be_pure :: proc(state: ^State, procedure: Value, line: int, what: string) {
	if pure := is_pure(procedure); pure != true_formula do has_to_hold(state, pure, line, what)
}

// What can be said about it in the clauses: less or order.less
name_of_unknown :: proc(procedure: Term) -> string {
	inside :: proc(value: Value, name: string, procedure: Term) -> string {
		if value.type != nil && value.kind == .Procedure do return name if value.ast == procedure else ""
		if value.type != nil && value.kind == .Record do for field, i in value.record.fields {
			if found := inside(get_field(value, i), fmt.tprintf("%s.%s", name, field.name), procedure); found != "" do return found
		}
		return ""
	}
	for param in verifier.entry do if name := inside(param.value, param.name, procedure); name != "" do return name
	return ""
}

log_what_is_unknown :: proc(check: Check) {
	if !verifier.asks_if_pure do return
	for part in subterms(check.condition) do if is_application(part) && function_of(part) == function("pure!", {int_sort}, bool_sort) {
		if name := name_of_unknown(argument(part, 0)); name != "" do detail("'%s' can be any procedure. If it always returns, returns the same for the same arguments and changes nothing: // @Verif requires is_pure(%s)", name, name)
	}
}

// The procedures that a clause calls, like less and order.less, also those that a pred calls with what it gets
called_in :: proc(node: ^Ast_Node, called: ^[dynamic]^Ast_Node) {
	MOST_FIELDS :: 4 // in order.next.next.less, which a recursive pred could go on with
	add :: proc(called: ^[dynamic]^Ast_Node, one: ^Ast_Node) {
		text := text_of_new_node(one)
		for other in called do if text_of_new_node(other) == text do return
		if strings.count(text, ".") <= MOST_FIELDS do append(called, one)
	}
	for part in nodes_in(node) do if is_call(part) {
		if part.text == CALLED do add(called, first(part))
		else if len(part.meanings) == 0 do add(called, make_node(.Ident, part.line, part.text))
		for pred in part.meanings do for one in (pred if pred.original == nil else pred.original).called {
			Renamed :: struct { pred: ^Pred, call: ^Ast_Node, is_right: bool }
			renamed := Renamed{pred, part, true}
			its := rewritten(one, &renamed, proc(renamed: ^Renamed, node: ^Ast_Node) -> bool {
				if node.type != .Ident do return false
				i, is_param := slice.linear_search(renamed.pred.params[:], node.text)
				renamed.is_right &&= is_param && i < len(renamed.call.children)
				if renamed.is_right do node^ = renamed.call.children[i]^
				return true
			})
			if renamed.is_right do add(called, its)
		}
	}
}

find_called_in_preds :: proc() {
	for changed := true; changed; {
		changed = false
		for pred in verifier.preds do if pred.body != nil {
			before := len(pred.called)
			called_in(pred.body, &pred.called)
			changed ||= len(pred.called) != before
		}
	}
}

// What the clauses of a theorem call. Before it that is in its parameters, and after it in its result and in the parameters that it changes.
// Who relies on the clauses also knows that from 'is_pure(f)' and 'f == less'.
functions_in_clauses :: proc(scope: ^Scope, is_after, is_relied_on: bool) -> []Value {
	theorem := scope.theorem
	functions: [dynamic]Value
	has_some := theorem.has_result && has_inside(theorem.result.type, {.Procedure})
	for param in theorem.params do has_some ||= has_inside(param.type, {.Procedure})
	if !has_some do return nil
	was_quiet, napplied := be_quiet(), len(verifier.applied)
	defer end_quiet(was_quiet)
	defer resize(&verifier.applied, napplied)
	for clause in theorem.spec.clauses do if (clause.type == .Requires || clause.type == .Ensures) && !clause.is_off {
		called: [dynamic]^Ast_Node
		called_in(clause.prop, &called)
		if is_relied_on && is_after == (clause.type == .Ensures) do for part in conjuncts_of_node(clause.prop) {
			if is_call(part) && part.text == "is_pure" && len(part.children) == 1 do append(&called, first(part))
			if part.id == .Eq do for side, i in part.children {
				known := evaluate_node(part.children[1 - i], scope) or_continue
				if known.type != nil && known.kind == .Procedure && is_about_values(known.type) && known_value(known) != nil do append(&called, side)
			}
		}
		for one in called {
			root := one
			for len(root.children) > 0 do root = first(root)
			its := -1
			for param, i in theorem.params do if param.name == root.text do its = i
			if is_after != (its < 0 || clause.type == .Ensures && is_of_caller(theorem, its)) do continue
			value := evaluate_node(one, scope) or_continue
			if value.type != nil && value.kind == .Procedure do append(&functions, value)
		}
	}
	return functions[:]
}

Use_Of_Procedure :: enum { Is_Called, Is_Compared, Is_Kept }

// What a theorem does with a procedure that it gets. Nobody knows that about a trusted one.
uses_of_procedure :: proc(theorem: ^Theorem, name: string, seen: []^Theorem = {}) -> (uses: bit_set[Use_Of_Procedure]) {
	if theorem.lit.body == nil || name == "" do return {.Is_Called, .Is_Kept}
	known: map[^ast.Ident]bool
	its :: proc(expression: ^ast.Expr, name: string) -> ^ast.Ident {
		ident, is_ident := strip_parens(expression).derived_expr.(^ast.Ident)
		return ident if is_ident && ident.name == name else nil
	}
	for selector in find_all(theorem.lit.body, ^ast.Selector_Expr) do known[selector.field] = true
	for both in find_all(theorem.lit.body, ^ast.Binary_Expr) do for side in ([2][2]^ast.Expr{{both.left, both.right}, {both.right, both.left}}) {
		if ident := its(side[0], name); ident != nil && plain_name(side[1]) == "nil" do known[ident], uses = true, uses + {.Is_Compared}
	}
	for call in find_all(theorem.lit.body, ^ast.Call_Expr) {
		if ident := its(call.expr, name); ident != nil do known[ident], uses = true, uses + {.Is_Called}
		callee := find_any_procedure(plain_name(call.expr))
		if callee == nil || callee.trusted || len(callee.params) != len(call.args) do continue
		for arg, i in call.args do if ident := its(arg, name); ident != nil {
			known[ident] = true
			if slice.contains(seen, callee) do continue
			uses += uses_of_procedure(callee, callee.params[i].name, slice.concatenate([][]^Theorem{seen, {theorem}}))
		}
	}
	for ident in find_all(theorem.lit.body, ^ast.Ident) do if ident.name == name && !known[ident] do uses += {.Is_Kept}
	return
}

// It is a condition if only the body says so.
is_never_nil :: proc(theorem: ^Theorem, param: Param) -> (never, is_condition: bool) {
	if param.type.kind != .Procedure do return
	called: [dynamic]^Ast_Node
	for clause in theorem.spec.clauses do called_in(clause.prop, &called)
	for clause in clauses_of(theorem) do for node in nodes_in(clause.prop) do if node.id == .Eq || node.id == .Neq { // then the clauses say what it is
		for side in node.children do if side.type == .Ident && side.text == param.name do return
	}
	for one in called do if one.type == .Ident && one.text == param.name do return true, false
	return uses_of_procedure(theorem, param.name) == {.Is_Called}, true
}

// What a caller doesn't know about the procedures that it gives to another one is a condition of its own result too, if that one could call them.
// For a generic one a T is a value that nobody can write to, but the caller knows better if it is a slice.
note_unknown_given :: proc(state: ^State, callee: ^Theorem, param: string, given: Value, name: string, line: int) {
	if !has_inside(given.type, {.Procedure}) || given.type.never_returns do return
	#partial switch given.kind {
	case .Procedure:
		if !is_about_values(given.type) || uses_of_procedure(callee, param) & {.Is_Called, .Is_Kept} == {} do return
		if !can_write(given.type) && is_pure(given) != true_formula do ends_and_changes_nothing(name)
		if can_write(given.type) && callee.lit.type.generic do must_be_pure(state, given, line, fmt.tprintf("'%s' could write to what '%s' gives it", name, callee.name))
	case .Record:
		if callee.lit.body == nil do return
		is_whole, fields := false, map[string]bool{}
		below: map[^ast.Expr]bool
		for selector in find_all(callee.lit.body, ^ast.Selector_Expr) do below[selector.expr], fields[selector.field.name] = true, true
		for ident in find_all(callee.lit.body, ^ast.Ident) do is_whole ||= ident.name == param && !below[ident]
		for field, i in given.record.fields do if is_whole || fields[field.name] do note_unknown_given(state, callee, "", get_field(given, i), fmt.tprintf("%s.%s", name, field.name), line)
	case: ends_and_changes_nothing(name)
	}
}

ends_and_changes_nothing :: proc(name: string) { add_once(&verifier.theorem.assumed, fmt.aprintf("if '%s' ends and changes nothing", name)) }

// A call in the code
call_value :: proc(state: ^State, procedure: Value, args: []Value, name: string, line: int) -> (result: Value, ok: bool) {
	pure := is_pure(procedure)
	if pure == true_formula do return apply_value(procedure, args), true
	if verifier.defining != nil {
		verifier.cannot_define = true
		return
	}
	if can_write(procedure.type) {
		must_be_pure(state, procedure, line, fmt.tprintf("'%s' could write to what it gets here", name))
		return apply_value(procedure, args), true
	}
	ends_and_changes_nothing(name)
	if procedure.type.element == nil do return {}, true
	return choose(bool_value(pure), apply_value(procedure, args), fresh_real(state, name, procedure.type.element))
}

caller_of :: proc(type: ^Type) -> ^z3.Func_Decl {
	sorts: [dynamic]^z3.Sort
	append(&sorts, int_sort)
	for param in type.params[:type.length] {
		append(&sorts, sort_of(param))
		if param.kind == .Slice do append(&sorts, int_sort)
	}
	add_once(&verifier.called_types, type)
	return function(fmt.tprintf("call!%d", number_of(type)), sorts[:], sort_of(type.element))
}

// If an unknown one turns out to be one of those that are known, then it returns what that returns.
facts_about_calls :: proc() -> []Term {
	facts: [dynamic]Term
	for &known, i in verifier.values do if slice.contains(verifier.called_types[:], known.type) {
		defer append(&facts, known.returns)
		if known.returns != nil do continue
		given, consts, fits := any_arguments(known.type)
		around := known.places[known.given:]
		its := int_const(i64(i + 1)) if len(around) == 0 else apply(function_with_number(i64(i + 1), known), ..around)
		called := apply(caller_of(known.type), ..slice.concatenate([][]Term{{its}, procedure_arguments(given)}))
		fact := implies(fits, equal(called, apply_value({type = known.type, ast = its}, given).ast))
		if all := slice.concatenate([][]Term{consts, around}); len(all) > 0 do fact = for_all(all, {pattern(called)}, fact)
		if len(around) > 0 do fact = and(fact, for_all(around, {pattern(its)}, not(equal(its, int_const(0)))))
		known.returns = fact
	}
	for type in verifier.called_types do if type.element.kind == .Int && type.element.range == .Nat {
		consts: [dynamic]Term
		for i in 0..<z3.get_domain_size(z3_context, caller_of(type)) do append(&consts, fresh_constant("argument", z3.get_domain(z3_context, caller_of(type), i)))
		called := apply(caller_of(type), ..consts[:])
		append(&facts, for_all(consts[:], {pattern(called)}, at_most(int_const(0), called)))
	}
	if verifier.asks_if_pure {
		pure := function("pure!", {int_sort}, bool_sort)
		append(&facts, apply(pure, int_const(0)))
		for known, i in verifier.values do if is_about_values(known.type) {
			around := known.places[known.given:]
			if len(around) == 0 do append(&facts, apply(pure, int_const(i64(i + 1))))
			else {
				says := apply(pure, apply(function_with_number(i64(i + 1), known), ..around))
				append(&facts, for_all(around, {pattern(says)}, says))
			}
		}
		for one in verifier.pure do append(&facts, apply(pure, one))
	}
	return facts[:]
}

apply_value :: proc(value: Value, args: []Value, closed := false) -> Value {
	if known := known_value(value); known != nil && known.pred != nil {
		result, _ := evaluate_pred(make_node(.Func, known.pred.place.line, known.name), known.pred, args, &Scope{theorem = verifier.theorem, closed = closed})
		return result
	} else if known != nil && known.body != nil {
		to := slice.concatenate([][]Term{procedure_arguments(args), make([]Term, argument_count(value.ast))})
		for i in 0..<argument_count(value.ast) do to[known.given + i] = argument(value.ast, i)
		for term in known.applied do append(&verifier.applied, replaced(term, known.places, to))
		return with_type_of_result({type = value.type.element, ast = replaced(known.body, known.places, to)})
	} else if known != nil do return apply_procedure(known.theorem, args, closed, they_fit = true)
	if value.type.element == nil do return {}
	result := Value{type = value.type.element}
	if is_operation(value.ast, z3.OP_ITE) {
		then, otherwise := value, value
		then.ast, otherwise.ast = argument(value.ast, 1), argument(value.ast, 2)
		result.ast = if_then_else(argument(value.ast, 0), apply_value(then, args, closed).ast, apply_value(otherwise, args, closed).ast)
		return result
	}
	result.ast = apply(caller_of(value.type), ..slice.concatenate([][]Term{{value.ast}, procedure_arguments(args)}))
	append(&verifier.applied, result.ast)
	verifier.comes_from_nowhere ||= has_floats(result.type)
	return with_type_of_result(result)
}

with_type_of_result :: proc(result: Value) -> Value { return as_exact(result) if has_no_limit(result.type) else to_int(result) if result.kind == .Int else result }

has_no_limit :: proc(type: ^Type) -> bool { return type.kind == .Int && (type.range == .Zahl || type.range == .Nat) }

evaluate_value_use :: proc(node: ^Ast_Node, given: []^Ast_Node, procedure: Value, scope: ^Scope) -> (value: Value, ok: bool) {
	args: [dynamic]Value
	name := node.text if node.text != CALLED else text_of_node(first(node))
	if !is_about_values(procedure) do return {}, clause_error(node, "'%s' gets a pointer, so a clause can't say what it returns", name)
	for arg in given {
		value := evaluate_node(arg, scope) or_return
		matches := len(args) < procedure.length
		if matches do value, matches = coerce(value, procedure.params[len(args)])
		if !matches do return {}, clause_error(arg, "'%s' has other parameters", name)
		append(&args, value if is_exact(value) && has_no_limit(procedure.params[len(args)]) else stored_int(value))
	}
	if len(args) != procedure.length do return {}, clause_error(node, "'%s' needs %d parameters", name, procedure.length)
	value = apply_value(procedure, args[:], scope.closed)
	return value, value.type != nil
}

match_type :: proc(wanted: ^ast.Expr, type: ^Type, names: ^map[string]^Type) {
	if type == nil do return
	#partial switch t in strip_parens(wanted).derived_expr {
	case ^ast.Typeid_Type: if t.specialization != nil do match_type(t.specialization, type, names)
	case ^ast.Poly_Type:
		names[t.type.name] = type
		if t.specialization != nil do match_type(t.specialization, type, names)
	case ^ast.Array_Type: if type.kind == .Slice && !type.is_dynamic || type.kind == .Array do match_type(t.elem, type.element, names)
	case ^ast.Dynamic_Array_Type: if type.is_dynamic do match_type(t.elem, type.element, names)
	case ^ast.Pointer_Type: match_type(t.elem, type_behind(type) if type.kind == .Pointer else type, names)
	case ^ast.Proc_Type: if type.kind == .Procedure && t.params != nil {
		i := 0
		for field in t.params.list do for _ in 0..<max(len(field.names), 1) {
			if i < type.length do match_type(field.type, type.params[i], names)
			i += 1
		}
		if t.results != nil && len(t.results.list) == 1 do match_type(t.results.list[0].type, type.element, names)
	}
	case ^ast.Call_Expr:
		if type.record != nil && type.kind != .Pointer && len(type.record.arguments) == len(t.args) do for argument, i in t.args do match_type(argument, type.record.arguments[i], names)
	}
}

instance_of :: proc(callee: ^Theorem, args: []Value) -> (instance: ^Theorem, ok: bool) {
	if !callee.lit.type.generic do return callee, true
	instance = new_clone(callee^)
	instance.type_names = {}
	// The signature is read again, and a map with the same memory would be lost when one of them grows.
	instance.changed, instance.only_elements, instance.initial, instance.disjoint = copy_of(callee.changed), copy_of(callee.only_elements), copy_of(callee.initial), copy_of(callee.disjoint)
	i := 0
	for field in callee.lit.type.params.list do for _ in 0..<max(len(field.names), 1) {
		if i < len(args) && field.type != nil { // times := 2 has none
			given, is_type := args[i].special.(^Type)
			if is_type do instance.type_names[plain_name(field.names[0])] = given
			match_type(field.type, given if is_type else args[i].type, &instance.type_names)
		}
		i += 1
	}
	for _, type in instance.type_names do known_for_numbers(type)
	if !read_signature(instance) do return instance, false
	// A Z3 declaration is monomorphic. A different instantiation can
	// still use the verified contract, but cannot reuse this function.
	for name, type in instance.type_names do if callee.type_names[name] != type do instance.declaration = nil
	return instance, true
}

// 'where a && b' and 'where a, b' say the same.
where_of :: proc(lit: ^ast.Proc_Lit) -> []^ast.Expr {
	conditions := slice.clone_to_dynamic(lit.where_clauses)
	for i := 0; i < len(conditions); i += 1 do if both, is_both := strip_parens(conditions[i]).derived_expr.(^ast.Binary_Expr); is_both && both.op.kind == .Cmp_And {
		conditions[i] = both.left
		append(&conditions, both.right)
		i -= 1
	}
	return conditions[:]
}

// intrinsics.type_is_integer(T)
name_of_integer :: proc(condition: ^ast.Expr) -> string {
	call, is_call := strip_parens(condition).derived_expr.(^ast.Call_Expr)
	if !is_call || len(call.args) != 1 do return ""
	selector, is_selector := strip_parens(call.expr).derived_expr.(^ast.Selector_Expr)
	return plain_name(call.args[0]) if is_selector && plain_name(selector.expr) == "intrinsics" && selector.field.name == "type_is_integer" else ""
}

read_where :: proc(theorem: ^Theorem) -> (ok: bool) {
	conditions := where_of(theorem.lit)
	if theorem.lit.type.params != nil do for field in theorem.lit.type.params.list do name_types(field, conditions)
	for clause in conditions {
		if name := name_of_integer(clause); name != "" do if known := verifier.type_names[name]; known != nil && !is_integer_type(known) do return unsupported(theorem.lit.pos, "a call that isn't what the 'where' says")
		// Without the other ones, like intrinsics.type_is_ordered(T), it is proved for more than what the compiler lets through.
		equation, is_equation := clause.derived_expr.(^ast.Binary_Expr)
		if !is_equation || equation.op.kind != .Cmp_Eq || plain_name(equation.left) == "" do continue
		name := plain_name(equation.left)
		if is_type_name(theorem, name) {
			type := read_type(equation.right, theorem.lit.pos) or_return
			if known := verifier.type_names[name]; known != nil && known != type do return unsupported(theorem.lit.pos, "a call that isn't what the 'where' says")
			verifier.type_names[name] = type
		} else do theorem.constants[name] = equation.right
	}
	return true
}

// $E in []$E is a type that nothing is known about, if it isn't in the 'where'
name_types :: proc(field: ^ast.Field, conditions: []^ast.Expr) {
	name_it :: proc(name: string, conditions: []^ast.Expr) {
		if name in verifier.type_names do return
		is_integer := false
		for condition in conditions {
			if equation, is_equation := condition.derived_expr.(^ast.Binary_Expr); is_equation && plain_name(equation.left) == name do return
			is_integer ||= name_of_integer(condition) == name
		}
		verifier.type_names[name] = unknown_type(name, is_integer)
	}
	inside :: proc(type: ^ast.Expr, conditions: []^ast.Expr) {
		if type == nil do return // x := 5
		#partial switch t in type.derived_expr {
		case ^ast.Array_Type: inside(t.elem, conditions)
		case ^ast.Dynamic_Array_Type: inside(t.elem, conditions)
		case ^ast.Poly_Type:
			if t.specialization != nil do inside(t.specialization, conditions)
			else do name_it(t.type.name, conditions)
		}
	}
	inside(field.type, conditions)
	if id := type_of_types(field); id != nil && id.specialization == nil do name_it(plain_name(field.names[0]), conditions)
	else if id != nil {
		inside(id.specialization, conditions)
		if name := plain_name(field.names[0]); name not_in verifier.type_names do if type, ok := read_type(id.specialization, field.pos); ok do verifier.type_names[name] = type
	}
}

// Of $T: typeid
type_of_types :: proc(field: ^ast.Field) -> ^ast.Typeid_Type {
	if field.type == nil || len(field.names) != 1 do return nil
	_, is_poly := field.names[0].derived_expr.(^ast.Poly_Type)
	return field.type.derived_expr.(^ast.Typeid_Type) or_else nil if is_poly else nil
}

// What a call gives for that, or nil if it isn't a type.
type_given :: proc(arg: ^ast.Expr, state: ^State) -> ^Type {
	be_quiet()
	#partial switch e in strip_parens(arg).derived_expr {
	case ^ast.Ident: return type_named(e.name) if lookup(state.env[:], e.name) == nil else nil
	case ^ast.Array_Type, ^ast.Matrix_Type, ^ast.Dynamic_Array_Type, ^ast.Pointer_Type, ^ast.Map_Type, ^ast.Bit_Set_Type, ^ast.Proc_Type: return read_type(arg, arg.pos) or_else nil
	case ^ast.Call_Expr: if record := record_in_code(e); record != nil do return type_of_record(record)
	}
	return nil
}

is_type_name :: proc(theorem: ^Theorem, name: string) -> bool {
	if theorem.lit.type.params != nil do for field in theorem.lit.type.params.list {
		if field.type != nil do if poly, is_poly := field.type.derived_expr.(^ast.Poly_Type); is_poly && poly.type.name == name do return true
	}
	return false
}

known_constant :: proc(theorem: ^Theorem, param: Param) -> Term {
	expression, is_known := theorem.constants[param.name]
	if !is_known do return nil
	be_quiet()
	state := State{path = true_formula}
	value, ok := evaluate_as(expression, &state, param.type, false)
	return value.ast if ok else nil
}

// name :: proc{f, g}: the one whose parameters fit. If there is more than one then it can only be used if they have the same clauses.
// The rest of its parameters can have a default, if there is a call that can be completed.
find_in_group :: proc(name: string, args: []Value, call: ^ast.Call_Expr = nil, places: []Maybe(Place) = nil) -> (found: ^Theorem) {
	value := find_declaration(name)
	if value == nil do return nil
	group, is_group := value.derived_expr.(^ast.Proc_Group)
	if !is_group do return nil
	be_quiet()
	has_unknown := false
	for member in group.args {
		member := member
		if condition, has_condition := member.derived_expr.(^ast.Binary_Expr); has_condition do member = condition.left
		theorem := find_procedure(plain_name(member))
		if theorem == nil do theorem = find_helper(plain_name(member))
		if theorem == nil {
			has_unknown = true
			continue
		}
		instance, fits := instance_of(theorem, args)
		fits &&= instance.supported && (len(instance.params) == len(args) || call != nil && len(instance.params) > len(args) && complete_args(call, theorem.lit.type) != nil)
		if fits do for arg, i in args {
			_, matches := coerce(arg, instance.params[i].type)
			fits &&= matches
			// What is behind a pointer stands for it here, so the types alone would allow a 10 for a ^int.
			if call != nil && instance.params[i].name in theorem.can_be_nil do fits &&= places[i] != nil || arg.kind == .Pointer || arg.kind == .Nil
		}
		if !fits do continue
		is_exact := instance == theorem
		for arg, i in args do is_exact &&= instance.params[i].type == (type_f64 if arg.type == type_written else arg.type)
		if is_exact do return theorem
		if found != nil && (!theorem.trusted || !found.trusted || text_of_clauses(found) != text_of_clauses(theorem)) do return nil
		if found == nil do found = theorem
	}
	return found if !has_unknown else nil
}

text_of_clauses :: proc(theorem: ^Theorem) -> string {
	texts: [dynamic]string
	for clause in theorem.spec.clauses do append(&texts, clause.text)
	return strings.join(texts[:], "\n")
}

change_dynamic_array :: proc(call: ^ast.Call_Expr, state: ^State) -> (result: Value, ok: bool) {
	operation := plain_name(call.expr)
	place, is_variable := place_of(call.args[0], state)
	array := value_of_target(state.env[place.variable].value, place.path) if is_variable else {}
	address, is_address := strip_parens(call.args[0]).derived_expr.(^ast.Unary_Expr)
	is_parameter := is_variable && place.variable < len(verifier.theorem.params) && plain_name(call.args[0]) != ""
	if operation == "clear" && is_variable && is_map(array) {
		change_place(state, place, make_struct(array.type, {fresh(state, "nothing", array.record.fields[IS_THERE].type), get_field(array, BELONGS)}), call.pos.line)
		assume(state, has_no_keys(value_of_target(state.env[place.variable].value, place.path))) // it isn't nil then
		return {}, true
	}
	is_pointer := is_variable && lookup(state.env[:], plain_name(call.args[0])) != nil && plain_name(call.args[0]) != state.env[place.variable].name
	if !is_parameter && !is_pointer && (!is_address || address.op.kind != .And) || !is_variable || array.type == nil || !array.is_dynamic do return {}, unsupported(call.pos, "'%s' of anything but a local dynamic array", operation)
	name := state.env[place.variable].name
	if place.low != nil do return {}, unsupported(call.pos, "'%s' of a copy, when the one that it comes from has the same memory,", operation)
	numbers: [dynamic]Term
	if operation != "append" do for arg in call.args[1:] do if operation != "inject_at" && operation != "assign_at" || len(numbers) == 0 do append(&numbers, (evaluate_kind(arg, state, .Int) or_return).ast)
	at := numbers[0] if len(numbers) > 0 else int_const(0)
	wants :: proc(state: ^State, call: ^ast.Call_Expr, condition: Term, what: string) { has_to_hold(state, condition, call.pos.line, fmt.tprintf("%s: %s", quoted(call), what)) }
	is_element := and(at_most(int_const(0), at), less(at, array.len))
	one_less := length_if(less(int_const(0), array.len), sub(array.len, int_const(1)))
	one_more :: proc(state: ^State, length: Term) -> Term {
		longer := add(length, int_const(1))
		if is_number(length) do longer = simplified(longer)
		assume(state, is_length(longer))
		return length_if(is_length(longer), longer)
	}
	switch operation {
	case "clear": array.len = int_const(0)
	case "reserve", "shrink": // only the memory
	case "pop":
		has_to_hold(state, less(int_const(0), array.len), call.pos.line, fmt.tprintf("'%s' is empty at this pop", name))
		array.len = one_less
		result = element_of(array, array.len)
	case "pop_front":
		has_to_hold(state, less(int_const(0), array.len), call.pos.line, fmt.tprintf("'%s' is empty at this pop_front", name))
		result = element_of(array, int_const(0))
		array.ast, array.len = elements_from(array.ast, int_const(1)), one_less
	case "ordered_remove", "unordered_remove":
		if len(numbers) != 1 do return {}, unsupported(call.pos, "%s", quoted(call))
		wants(state, call, is_element, "the index is out of bounds")
		if operation == "ordered_remove" do array.ast = with_a_gap(state, name, array, at, int_const(1))
		else do array.ast = with_element(array.ast, at, element_at(array.ast, sub(array.len, int_const(1))))
		array.len = one_less
	case "remove_range":
		if len(numbers) != 2 do return {}, unsupported(call.pos, "%s", quoted(call))
		wants(state, call, and(at_most(int_const(0), at), and(at_most(at, numbers[1]), at_most(numbers[1], array.len))), "the range is out of bounds")
		removed := sub(numbers[1], at)
		array.ast = with_a_gap(state, name, array, at, removed)
		array.len = length_if(is_between(removed, {0, 0}), array.len) if removed == int_const(0) else length_if(at_most(removed, array.len), simplified(sub(array.len, removed)))
	case "inject_at", "assign_at":
		if len(call.args) != 3 do return {}, unsupported(call.pos, "%s", quoted(call))
		value := evaluate_as(call.args[2], state, array.type.element, false) or_return
		may_be_kept(state, value, call.args[2], is_element = true) or_return
		wants(state, call, and(at_most(int_const(0), at), at_most(at, array.len)), "it is behind the end, and what would be in between isn't supported")
		if operation == "inject_at" do array.ast, array.len = with_a_gap(state, name, array, at, int_const(-1)), one_more(state, array.len)
		else do array.len = if_then_else(less(at, array.len), array.len, one_more(state, array.len))
		array.ast = with_element(array.ast, at, stored(array.type.element, value))
	case "resize":
		if len(numbers) != 1 do return {}, unsupported(call.pos, "%s", quoted(call))
		wants(state, call, at_most(int_const(0), at), "the new length is negative")
		assume(state, is_length(at)) // as for make(): the memory is enough
		array.ast, array.len = with_zeros(state, name, array, at), length_if(is_length(at), at)
	case "append":
		values := make([]Value, len(call.args) - 1)
		is_rest := call.ellipsis.kind == .Ellipsis // append(&a, ..more)
		if is_rest && has_map(array.type.element) do return {}, unsupported(call.pos, "a copy of elements with a map in them (a change of one would be a change of the other too)")
		for arg, i in call.args[1:] do values[i] = (evaluate(arg, state) or_return) if is_rest else evaluate_as(arg, state, array.type.element, false) or_return
		for value, i in values {
			if !is_rest do may_be_kept(state, value, call.args[i + 1], is_element = true) or_return
			if is_rest {
				array = joined_slices(state, name, array, value) or_return
				continue
			}
			array.ast = with_element(array.ast, array.len, stored(array.type.element, value))
			array.len = one_more(state, array.len)
		}
	}
	is_longer := slice.contains(CAN_MOVE, operation)
	if operation != "clear" && operation != "pop" do elements_change(state, state.env[place.variable].value, place, call.pos, is_all = true, is_given_back = is_longer) or_return
	if is_longer do array.memory = new_memory(state) // whoever else had it can't use it any more
	change_place(state, place, array, call.pos.line)
	forget_places_in(state, place.variable, place.path)
	return result, true
}

MOST_MOVED :: 16

// The elements from 'at' on come from 'by' further behind, or from before that if it is less than zero.
with_a_gap :: proc(state: ^State, name: string, array: Value, at, by: Term) -> Term {
	first, first_known := known_number(simplified(at))
	step, step_known := known_number(simplified(by))
	length, length_known := known_number(array.len)
	if first_known && step_known && length_known && length <= MOST_MOVED {
		moved := array.ast
		for i in first..<length + max(-step, 0) do if i + step >= first do moved = with_element(moved, int_const(i), element_at(array.ast, int_const(i + step)))
		return moved
	}
	moved, k := fresh_constant(name, sort_in(array.ast)), fresh_constant("k", int_sort)
	new, old := element_at(moved, k), element_at(array.ast, k)
	assume(state, for_all({k}, {pattern(new)}, equal(new, if_then_else(less(k, at), old, element_at(array.ast, add(k, by))))))
	// The same for who looks at one of the old elements. The ones in the gap are gone.
	if allowed_in_pattern(old) do assume(state, for_all({k}, {pattern(old)}, and(implies(less(k, at), equal(new, old)), implies(at_most(at, sub(k, by)), equal(element_at(moved, sub(k, by)), old)))))
	return moved
}

with_zeros :: proc(state: ^State, name: string, array: Value, length: Term) -> Term {
	nothing := zero(array.type.element).ast
	before, before_known := known_number(array.len)
	after, after_known := known_number(simplified(length))
	if before_known && after_known && after - before <= MOST_MOVED {
		longer := array.ast
		for i in before..<after do longer = with_element(longer, int_const(i), nothing)
		return longer
	}
	longer, k := fresh_constant(name, sort_in(array.ast)), fresh_constant("k", int_sort)
	new, old := element_at(longer, k), element_at(array.ast, k)
	is_new := and(at_most(array.len, k), less(k, length))
	assume(state, for_all({k}, {pattern(new)}, equal(new, if_then_else(is_new, nothing, old))))
	if allowed_in_pattern(old) do assume(state, for_all({k}, {pattern(old)}, implies(not(is_new), equal(new, old))))
	return longer
}

// What append(&a, ..more) makes of a
joined_slices :: proc(state: ^State, name: string, before, more: Value) -> (joined: Value, ok: bool) {
	if more.kind != .Slice || more.type.element != before.type.element do return
	longer := add(before.len, more.len)
	assume(state, is_length(longer))
	joined = before
	joined.len = length_if(is_length(longer), longer)
	joined.ast = more.ast
	if before.len == int_const(0) do return joined, true
	joined.ast = fresh_constant(name, sort_of(before.type))
	k := fresh_constant("k", int_sort)
	for part in ([2][2]Value{{before, int_value(int_const(0))}, {more, int_value(before.len)}}) {
		old, new := element_at(part[0].ast, k), element_at(joined.ast, add(part[1].ast, k))
		assume(state, for_all({k}, {pattern(old)}, implies(and(at_most(int_const(0), k), less(k, part[0].len)), equal(new, old))))
	}
	new, i := element_at(joined.ast, k), sub(k, before.len)
	assume(state, for_all({k}, {pattern(new)}, equal(new, if_then_else(less(k, before.len), element_at(before.ast, k), element_at(more.ast, i)))))
	return joined, true
}

name_behind :: proc(expression: ^ast.Expr) -> string {
	if expression == nil do return ""
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Ident: return e.name
	case ^ast.Unary_Expr: return name_behind(e.expr) if e.op.kind == .And else ""
	case ^ast.Slice_Expr: return name_behind(e.expr)
	case ^ast.Call_Expr:
		if _, is_type := strip_parens(e.expr).derived_expr.(^ast.Array_Type); is_type && len(e.args) == 1 do return name_behind(e.args[0])
	}
	return ""
}
