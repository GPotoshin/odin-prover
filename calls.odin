package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"

/*
A call is what the clauses of the procedure say: its requires has to be true, and only its ensures is known afterwards. A procedure without any clauses
is executed where it is called.
*/

is_named :: proc(argument: ^ast.Expr) -> bool { _, is_one := argument.derived_expr.(^ast.Field_Value); return is_one }

// fmt.println(x) and log.info(x) change nothing that a clause could speak about. What is in their arguments still has to be right.
only_prints :: proc(call: ^ast.Call_Expr, state: ^State) -> bool {
	selector, is_selector := strip_parens(call.expr).derived_expr.(^ast.Selector_Expr)
	if !is_selector || lookup(state.env[:], plain_name(selector.expr)) != nil do return false
	source := source_of(call.pos.line)
	if source == nil || source.file == nil do return false
	for other in source.file.tree.imports {
		path := strings.trim(other.relpath.text, "\"`")
		if (other.name.text if other.name.text != "" else name_of_import(path)) != plain_name(selector.expr) do continue
		name := selector.field.name
		if path == "core:fmt" do return strings.has_prefix(name, "print") || strings.has_prefix(name, "eprint")
		if path == "core:log" do return slice.contains([]string{"debug", "debugf", "info", "infof", "warn", "warnf", "error", "errorf"}, name)
	}
	return false
}

// delete(a) and free(p), after which there is nothing left that could be used.
give_back :: proc(call: ^ast.Call_Expr, state: ^State) -> (ok: bool) {
	place, is_variable := place_of(call.args[0], state)
	if is_variable && is_shared_slice(state, place) && place.low == nil && built_in_called(call) == "delete" {
		elements_change(state, state.env[place.variable].value, place, call.pos, is_all = true, is_given_back = true) or_return
		gone := fresh(state, "deleted", value_of_target(state.env[place.variable].value, place.path).type)
		gone.memory = int_const(GIVEN_BACK)
		change_place(state, place, gone, call.pos.line)
		forget_places_in(state, place.variable, place.path)
		return true
	}
	if !is_variable || len(place.path) > 0 || place.low != nil || place.variable < len(verifier.theorem.params) do return unsupported(call.pos, "%s of something that isn't a local variable with memory of its own", quoted(call))
	elements_change(state, state.env[place.variable].value, place, call.pos, is_all = true, is_given_back = true) or_return
	variable := &state.env[place.variable]
	is_owner := built_in_called(call) == "delete" && (variable.value.kind == .Slice || is_map(variable.value)) || built_in_called(call) == "free" && variable.name == NEW
	if !is_owner do return unsupported(call.pos, "%s, because something else could still point there,", quoted(call))
	forget_places_in(state, place.variable)
	for &binding, i in state.env do if known, is_place := binding.value.special.(^Place); i == place.variable || is_place && known.variable == place.variable do binding.value.special = &gone
	return true
}

// Which procedure of Odin itself this is. The user can have an append() or a max() too.
built_in_called :: proc(call: ^ast.Call_Expr) -> string {
	name := plain_name(call.expr)
	if name == "" do return ""
	// '@builtin' says that it is Odin's own, even when the package that is verified declares it itself: base:runtime has assert
	// and ensure in core_builtin.odin, and their bodies use the context. A file that declares its own 'assert' (test/wrong/own_names
	// does) has no such mark, so that one is still the user's.
	if declaration, _ := declaration_of(name); declaration != nil do return name if is_marked_builtin(declaration) else ""
	return name
}

is_marked_builtin :: proc(declaration: ^ast.Value_Decl) -> bool {
	for attribute in declaration.attributes do for elem in attribute.elems do if plain_name(elem) == "builtin" do return true
	return false
}

// What matters is only that nothing goes wrong in there.
evaluate_only :: proc(args: []^ast.Expr, state: ^State, may_write: bool) -> (ok: bool) {
	for arg in args do if _, is_pointer := pointed_at(arg, state); !is_pointer do _ = evaluate_outer(arg.derived_expr.(^ast.Field_Value).value if is_named(arg) else arg, state, may_write) or_return
	return true
}

// Only the clauses of the called procedure are used, never its body.
execute_call :: proc(call: ^ast.Call_Expr, state: ^State, may_write: bool, known: ^Theorem = nil) -> (result: Value, ok: bool) {
	if is_too_late() do return
	if only_prints(call, state) {
		return {}, evaluate_only(call.args, state, false)
	}
	if selector, is_selector := strip_parens(call.expr).derived_expr.(^ast.Selector_Expr); is_selector && plain_name(selector.expr) != "" && lookup(state.env[:], plain_name(selector.expr)) == nil {
		return {}, unsupported(call.pos, "calling '%s.%s', which has no clauses in collections/ or in its package,", plain_name(selector.expr), selector.field.name)
	}
	variable: ^Binding
	name := plain_name(call.expr)
	if name == "" { // o.less(x, y)
		called := evaluate(call.expr, state) or_return
		if called.kind != .Procedure do return {}, unsupported(call.pos, "calling %s", quoted(call.expr))
		name, variable = code_of(call.expr), new_clone(Binding{value = called})
	}
	// It stops the program, so after it the condition is true. This is written here as well as in the switch below, because the name can
	// be bound in the environment, and then the switch is not reached at all ('base:runtime' declares both of them itself).
	if name == "assert" || name == "ensure" do if built_in_called(call) == name && len(call.args) > 0 {
		condition := evaluate_outer(call.args[0], state, true) or_return
		if condition.kind != .Bool do return {}, unsupported(call.pos, "%s of %s", name, quoted(call.args[0]))
		if name == "assert" do must_be_true(state, condition.ast, call.pos.line, {kind = .Assert})
		else do verifier.theorem.may_be_stopped, verifier.cannot_define = true, true
		if name == "ensure" || verifier.defining == nil do assume(state, condition.ast)
		return {}, true
	}
	if variable == nil do variable = lookup(state.env[:], name)
	call := call
	if variable != nil && variable.value.kind == .Procedure {
		has_to_hold(state, is_a_procedure(variable.value), call.pos.line, fmt.tprintf("'%s' is nil when it is called", name))
		call = with_self(call, variable.value, state)
		if variable.value.type.never_returns {
			evaluate_only(call.args, state, true) or_return
			assume(state, false_formula)
			return {}, true
		}
		if !is_about_values(variable.value) {
			known := known if known != nil else known_procedure(variable.value)
			if known == nil do return execute_one_of_them(call, variable.value, state, may_write)
			name, variable = known.key, nil
		}
	}
	original := find_procedure(name) if variable == nil && built_in_called(call) == "" else nil
	if original == nil && variable == nil && built_in_called(call) != "" do for used in find_all(call, ^ast.Ident) do must_not_be_nil(state, used.name, call.pos.line)
	// A builtin is never executed, and it doesn't need to be allowed to write: 'assert' only stops the program.
	if original == nil && variable == nil && len(call.args) > 0 do switch built_in_called(call) {
	case "assert", "ensure": // it stops the program, so after it the condition is true
		condition := evaluate_outer(call.args[0], state, true) or_return
		if condition.kind != .Bool do return {}, unsupported(call.pos, "%s of %s", name, quoted(call.args[0]))
		if name == "assert" do must_be_true(state, condition.ast, call.pos.line, {kind = .Assert})
		else do verifier.theorem.may_be_stopped, verifier.cannot_define = true, true
		if name == "ensure" || verifier.defining == nil do assume(state, condition.ast)
		return {}, true
	case "append", "pop", "clear", "ordered_remove", "unordered_remove", "remove_range", "inject_at", "assign_at", "resize", "reserve", "shrink", "pop_front": if may_write do return change_dynamic_array(call, state)
	case "delete", "free": if may_write do return {}, give_back(call, state)
	case "copy": if may_write do return copy_elements(call, state)
	case "delete_key": if may_write do return {}, delete_key_of(call, state)
	}
	if original == nil && variable == nil && built_in_called(call) == "new" && len(call.args) == 1 {
		type := read_type(call.args[0], call.pos) or_return
		return or_unsupported(pointer_to(zero(type)), call.pos, "new() of this")
	}
	outer, result_of_outer := verifier.done_call, verifier.done_result
	if inner := inner_call(call, state) if may_write else nil; inner != nil {
		first := evaluate_outer(inner, state, true) or_return
		verifier.done_call, verifier.done_result = inner, first
	}
	values := make([]Value, len(call.args))
	places := make([]Maybe(Place), len(call.args)) // of the variables that they point to
	for arg, i in call.args {
		if type := type_given(arg, state); type != nil {
			values[i] = {type = type_typeid, ast = true_formula, special = type}
			continue
		}
		if lit, literal := strip_parens(arg).derived_expr.(^ast.Comp_Lit); literal && lit.type == nil && variable == nil {
			callee := original if original != nil else find_helper(name)
			if callee != nil && callee.supported && i < len(callee.params) && has_fields(callee.params[i].type) {
				values[i] = evaluate_as(arg, state, callee.params[i].type, false) or_return
				continue
			}
		}
		if place, is_pointer := pointed_at(arg, state); is_pointer {
			values[i], places[i] = value_of_target(state.env[place.variable].value, place.path), place
			address, is_address := strip_parens(arg).derived_expr.(^ast.Unary_Expr)
			if is_address do _ = evaluate(address.expr, state) or_return // the indices in there
			if first := state.env[place.variable]; is_address && place.variable < len(verifier.theorem.params) && first.value.kind != .Slice && !verifier.theorem.changed[first.name] do return {}, unsupported(arg.pos, "the address of a parameter")
		} else do values[i] = evaluate_outer(arg, state, false) or_return
		must_be_there(state, values[i], call.pos.line, quoted(arg))
	}
	verifier.done_call, verifier.done_result = outer, result_of_outer
	if original == nil && variable == nil {
		original = find_in_group(name, values, call, places)
		if original != nil && len(call.args) < len(original.params) {
			completed := new_clone(call^)
			completed.expr, completed.args = identifier(call, original.key), complete_args(call, original.lit.type)
			return execute_call(completed, state, may_write)
		}
		// A procedure that Odin marks '@builtin' is not one to execute, whatever its body looks like.
		helper := find_helper(name if original == nil else original.key) if built_in_called(call) == "" else nil
		if helper != nil do return execute_helper(helper, call, values, places, state, may_write)
	}
	if variable != nil && variable.value.kind == .Procedure {
		for &value, i in values {
			matches := i < variable.value.length
			if matches do value, matches = coerce(value, variable.value.params[i])
			if !matches do return {}, unsupported(call.pos, "calling '%s' with these arguments", name)
		}
		if len(values) != variable.value.length do return
		if result := variable.value.type.element; result != nil && has_map(result) do return {}, unsupported(call.pos, "calling '%s', which could return a map that somebody else has too,", name)
		return call_value(state, variable.value, values, name, call.pos.line)
	}
	if original == nil do return {}, unsupported(call.pos, "calling '%s', which isn't a procedure with clauses,", name_in_file(name))
	callee, is_supported := instance_of(original, values)
	if !is_supported || !callee.supported do return {}, unsupported(call.pos, "calling '%s'", name)
	// Where it was proved, T was a type that has no map.
	if callee != original && (callee.has_result || len(callee.changed) > 0) do for type_name, type in callee.type_names do if original.type_names[type_name] != type && type != nil && has_map(type) {
		return {}, unsupported(call.pos, "calling '%s' with a %s that has a map in it", name, type_name)
	}
	if len(call.args) != len(callee.params) || call.ellipsis.kind == .Ellipsis do return {}, unsupported(call.pos, "a call with a different number of arguments")
	if returns_a_part(callee) do return {}, unsupported(call.pos, "calling '%s', which returns a part of what it gets,", name)
	if (len(callee.changed) > 0 || len(callee.changed_ghosts) > 0 && len(verifier.heap_columns) > 0) && !may_write do return {}, needs_a_name(call)
	check_heap_call(callee, find_procedure(name), call) or_return
	nils := pass_variables(callee, call, values, places, state) or_return
	args := make([]Binding, len(call.args))
	for arg, i in call.args {
		args[i].name, args[i].is_of_caller, args[i].is_nil = callee.params[i].name, is_of_caller(callee, i), nils[i]
		args[i].value = as_type(values[i], callee.params[i].type, arg) or_return
		if never, _ := is_never_nil(callee, callee.params[i]); never do has_to_hold(state, is_a_procedure(args[i].value), call.pos.line, fmt.tprintf("'%s' is nil, and '%s' may call it", callee.params[i].name, callee.name))
		if known := known_constant(callee, callee.params[i]); known != nil && simplified(equal(known, args[i].value.ast)) != true_formula do return {}, unsupported(arg.pos, "a call that isn't what the 'where' says")
		if args[i].value.kind != .Slice do continue
		for other, j in args[:i] {
			needed := callee.disjoint[{other.name, args[i].name}] || needs_separation(callee, other.name, args[i].name)
			if other.value.kind != .Slice || !needed do continue
			if !known_disjoint(state, call.args[j], arg, values[j], values[i], call.pos.line) do return {}, unsupported(call.pos, "calling '%s' with slices that may overlap", name)
		}
	}
	if verifier.defining != nil {
		if callee.declaration == nil || len(callee.changed) > 0 do return
		values := make([]Value, len(args))
		for arg, i in args do values[i] = arg.value
		return apply_procedure(original, values, original == verifier.defining || callee.runs[verifier.defining]), true
	}
	for argument, i in args do for broken in type_invariants(argument.value) {
		must_be_true(state, broken.condition, call.pos.line, {kind = .Call, whose = fmt.tprintf("%s with this '%s'", name, callee.params[i].name), clause = broken.clause.text})
	}
	args = with_ghosts(args, ghosts_in(state.env[:]))
	before := Scope{theorem = callee, env = args, old = args, known = state.path}
	for clause in callee.spec.clauses {
		if clause.type != .Requires || says_disjoint(clause) && is_about_owners(callee, clause) || is_about_witness(clause) do continue
		condition := evaluate_clause(clause, &before, is_claimed = true) or_return
		must_be_true(state, condition, call.pos.line, {kind = .Call, whose = name, clause = clause.text}, verifier.clause_has_facts)
	}
	for function in functions_in_clauses(&before, is_after = false, is_relied_on = false) do must_be_pure(state, function, call.pos.line, fmt.tprintf("the clauses of '%s' need a procedure that changes nothing", name))
	for arg, i in args do note_unknown_given(state, callee, arg.name, arg.value, strings.trim_prefix(code_of(call.args[i]), "&") if i < len(call.args) else arg.name, call.pos.line) // there are ghosts and what has a default, too
	choose_witnesses(state, callee, &before, call.pos.line) or_return
	args = before.env
	if may_come_back(original) {
		if verifier.measure == nil {
			if verifier.ending != nil && original.runs[verifier.theorem] do check_endings(state, verifier.ending, arguments_by_role(original, args), original)
			else do verifier.theorem.may_not_end = true
		} else {
			measure: []Term
			for clause in callee.spec.clauses do if clause.type == .Decreases do measure = evaluate_measure(clause.prop, &before) or_return
			if measure == nil do verifier.theorem.may_not_end = true
			else do must_be_smaller(state, measure, verifier.measure, call.pos.line, fmt.tprintf("the call of %s", name))
		}
	}
	env := slice.clone(args)
	memory := state.memory
	call_changes(state, call, env, places, callee) or_return
	are_counted := others_make_memory(state)
	regions := regions_of(callee, &before) or_return
	says_where := says_what_it_writes(callee)
	for &arg, i in env do if callee.changed[arg.name] {
		place, is_variable := places[i].?
		if !is_variable do place, is_variable = place_of(call.args[i], state)
		if !is_variable do continue // something new, and nobody can look at it later
		variable := state.env[place.variable].name
		written: [dynamic]Region
		if says_where do for region in regions do if region.column == "" && region.variable == i do append(&written, as_seen_by_caller(region, place))
		if !says_where do append(&written, all_of_argument(place, arg.value, callee.resized[arg.name]))
		if len(written) == 0 do continue
		if arg.value.kind != .Slice {
			before := arg.value // a field that the callee doesn't write can have the same memory as one that it does, see call_changes()
			arg.value = after_writes(state, arg.value, {variable = i}, regions, variable) if says_where else fresh_real(state, variable, arg.value.type)
			if its := writes_only_fields(callee, i); its != nil && !says_where do arg.value = with_old_fields(state, arg.value, before, its^, arg.name, memory, callee.only_elements[arg.name])
			if are_counted do assume_memory_of_call(state, arg.value, args, memory)
			change_place(state, place, arg.value, call.pos.line, ..written[:])
			continue
		}
		before, is_resized := values[i], callee.resized[arg.name]
		if says_where && !is_resized do arg.value = after_writes(state, arg.value, {variable = i}, regions, variable)
		else if callee.changes == nil || !only_deep(callee.changes^, arg.name, arg.value) do arg.value = fresh(state, variable, arg.value.type, nil if is_resized else arg.value.len)
		whole := as_slice(value_of_target(state.env[place.variable].value, place.path))
		change_part(state, &whole, before, arg.value)
		if low, is_part := before.special.(Term); is_part do arg.value.ast = elements_from(whole.ast, low) // so what the callee says is about the whole one
		if is_resized do whole.len, whole.memory = arg.value.len, new_memory(state)
		change_place(state, place, whole, call.pos.line, ..written[:])
		if is_resized do forget_places_in(state, place.variable, place.path)
	}
	if callee.has_result && callee.declaration != nil && may_rely_on(original) {
		values := make([]Value, len(callee.params))
		for &value, i in values do value = args[i].value
		result = apply_procedure(original, values, false)
		assume(state, fits_type(result.type, result.ast))
	} else if callee.has_result do result = fresh_real(state, name, callee.result.type)
	if callee.has_result && result.kind == .Slice do result.memory = new_memory(state)
	if callee.has_result && are_counted && (result.kind != .Slice || has_inner_slices(result.type)) do assume_memory_of_call(state, result, args, memory)
	assume(state, type_invariant(result))
	if callee.lit.type.diverging do assume(state, false_formula)
	change_ghosts(state, callee, env, regions, says_where, call.pos.line)
	state.abstract = true
	after := Scope{theorem = callee, env = env, old = args, result = new_clone(result), known = state.path}
	verifier.is_nowhere_proved = original.trusted
	defer verifier.is_nowhere_proved = false
	for clause in callee.spec.clauses do if clause.type == .Ensures && !clause.follows {
		assume(state, evaluate_clause(clause, &after) or_return)
		if clause.prop.type == .Forall && callee.has_result && !verifier.is_small do assume_for_results(state, clause.prop, &after, result)
	}
	assume_pure(functions_in_clauses(&after, is_after = true, is_relied_on = true))
	assume_for_witnesses(state, callee, &after, call.pos.line) or_return
	if verifier.defining == nil && original.trusted { // what the others give is finite if they are proved, or the result says 'if' because of them
		new: [dynamic]Value
		if callee.has_result do append(&new, result)
		for arg in env do if callee.changed[arg.name] do append(&new, arg.value)
		come_from_outside(fmt.tprintf("what %s gives", name), new[:], callee.spec.clauses[:], .Ensures, &after, call.pos.line)
	}
	add_once(&verifier.theorem.calls, original)
	return result, true
}

// Odin may calculate the parts of an expression in another order than they are written in.
needs_a_name :: proc(call: ^ast.Call_Expr) -> bool {
	return not_verified(call.pos.line, "'%s' changes one of its parameters, so its result needs a name first: value := %s", plain_name(call.expr), quoted(call)[1:len(quoted(call))-1])
}

// p in a procedure that changes what is behind it. Then p is the variable, and nobody can give it nil.
is_variable_of_caller :: proc(name: string, state: ^State) -> bool {
	known := lookup(state.env[:], name)
	return known != nil && known.is_of_caller
}

is_of_caller :: proc(theorem: ^Theorem, param: int) -> bool { return theorem.changed[theorem.params[param].name] && theorem.params[param].type.kind != .Slice && !theorem.only_elements[theorem.params[param].name] }

// Two parameters are never the same variable if one of them is changed, and nobody keeps a pointer to one. So a call only changes the
// variables that it gets.
pass_variables :: proc(callee: ^Theorem, call: ^ast.Call_Expr, values: []Value, places: []Maybe(Place), state: ^State) -> (nils: []Term, ok: bool) {
	nils = make([]Term, len(callee.params))
	for param, i in callee.params {
		place, is_place := places[i].?
		is_nil := is_nil_here(state, plain_name(call.args[i])) if is_place else nil
		if is_nil == nil do is_nil = false_formula
		if callee.changed[param.name] && !callee.only_elements[param.name] {
			if param.name in callee.can_be_nil do nils[i] = false_formula
			if callee.can_be_nil[param.name] {
				nils[i] = is_nil
				if values[i].kind == .Nil {
					values[i], nils[i] = fresh(state, "nothing", param.type), true_formula
					continue
				}
			} else if is_nil != false_formula || values[i].kind == .Nil && param.type.kind != .Slice {
				if !is_place do is_nil, values[i] = true_formula, fresh(state, "nothing", param.type)
				has_to_hold(state, not(is_nil), call.pos.line, fmt.tprintf("'%s' changes what is behind its '%s', and that is nil", callee.name, param.name))
				if !is_place do continue
			}
			if linked := values[i].record; !is_place && values[i].kind == .Pointer && !is_holder(linked) do return nil, needs_the_tag(linked, fmt.tprintf("calling '%s', which changes what is behind %s,", callee.name, quoted(call.args[i])), call.pos.line)
			if param.type.kind != .Slice && !is_place do return nil, unsupported(call.args[i].pos, "calling '%s', which changes its '%s', with anything but a pointer to a local variable,", callee.name, param.name)
			if !is_place do place = place_of(call.args[i], state) or_continue
			for arg, j in call.args do if j != i {
				other, is_other := places[j].?
				if !is_other && values[j].kind == .Slice && param.type.kind != .Slice do other, is_other = place_of(arg, state)
				if !is_other do continue
				what := fmt.tprintf("'%s' changes %s, and that is the same as %s", callee.name, quoted(call.args[i]), quoted(arg))
				if !must_be_apart(state, place, other, call.pos.line, what) do return nil, unsupported(call.args[i].pos, "calling '%s' with '%s' twice, when it changes one of them,", callee.name, state.env[place.variable].name)
			}
		} else if is_place && param.type.kind == .Pointer {
			keeps := callee.has_result && can_lead_into(callee.result.type, param.type.record)
			for other in callee.params do keeps ||= callee.changed[other.name] && can_lead_into(other.type, param.type.record)
			if keeps do return nil, unsupported(call.args[i].pos, "a pointer to '%s' for '%s', which could keep it,", state.env[place.variable].name, callee.name)
			values[i] = pointer_to(values[i]) or_return
			if is_nil != false_formula do values[i] = choose(bool_value(is_nil), zero(values[i].type), values[i]) or_return
		}
	}
	return nils, true
}

// 'forall x: int :: count(result, x) == ...' is most useful for x = result.value, and there is nothing else that says so.
assume_for_results :: proc(state: ^State, clause: ^Ast_Node, scope: ^Scope, result: Value) {
	try :: proc(state: ^State, clause: ^Ast_Node, scope: ^Scope, value: Value, type: ^Type, guard: Term) {
		if value.type == type {
			inner := scope^
			inner.bound = slice.clone_to_dynamic(scope.bound[:])
			append(&inner.bound, Binding{name = first(clause).text, value = value})
			if says, ok := evaluate_node(last(clause), &inner); ok && says.kind == .Bool do assume(state, implies(guard, says.ast))
		}
		is_node := value.kind == .Pointer
		if is_node && guard == true_formula || value.kind == .Record do for _, i in value.record.fields do try(state, clause, scope, get_field(value, i), type, not(is_nil(value)) if is_node else guard)
	}
	variable := first(clause)
	if len(clause.children) != 2 || variable.type_name.name == IN_RANGE do return
	be_quiet()
	keep_type_names()
	verifier.type_names = copy_of(scope.theorem.type_names)
	if type, ok := named_type(variable, variable.type_name); ok do try(state, clause, scope, result, type, true_formula)
}

may_come_back :: proc(callee: ^Theorem) -> bool {
	reached: [dynamic]^Theorem
	append(&reached, callee)
	for i := 0; i < len(reached); i += 1 {
		if reached[i] == verifier.theorem do return true
		// In r.is_map the selector is a field, not a reference to a
		// procedure called is_map. Imported names were resolved earlier.
		fields: map[^ast.Ident]bool
		for selector in find_all(reached[i].lit.body, ^ast.Selector_Expr) do fields[selector.field] = true
		for ident in find_all(reached[i].lit.body, ^ast.Ident) {
			if fields[ident] do continue
			if theorem := find_procedure(ident.name); theorem != nil && !slice.contains(reached[:], theorem) do append(&reached, theorem)
		}
	}
	return false
}

// Can slices with these elements share memory? Not without a trick like transmute if none of them has an array of the other.
may_overlap :: proc(a, b: ^Type) -> bool {
	has_array_of :: proc(type, element: ^Type) -> bool {
		#partial switch type.kind {
		case .Array: return type.element == element || has_array_of(type.element, element)
		case .Record: for field in type.record.fields do if field.type.kind != .Pointer && has_array_of(field.type, element) do return true
		}
		return false
	}
	return a == b || a.kind == .Unknown || b.kind == .Unknown || has_array_of(a, b) || has_array_of(b, a)
}

known_disjoint :: proc(state: ^State, x, y: ^ast.Expr, a, b: Value, line: int) -> bool {
	first, first_ok := place_of(x, state)
	second, second_ok := place_of(y, state)
	is_shared := first_ok && is_shared_slice(state, first) || second_ok && is_shared_slice(state, second)
	if is_shared || !first_ok && !is_new_slice(x) || !second_ok && !is_new_slice(y) {
		has_to_hold(state, is_apart_from(state.path, a, b), line, fmt.tprintf("%s and %s are the same memory", quoted(x), quoted(y)))
		return true
	}
	if !first_ok || !second_ok do return true
	if first.variable == second.variable do return false
	if max(first.variable, second.variable) >= len(verifier.theorem.params) do return true
	a, b := state.env[first.variable], state.env[second.variable]
	if a.value.kind == .Slice && b.value.kind == .Slice && !may_overlap(a.value.type.element, b.value.type.element) do return true
	return verifier.theorem.disjoint[{a.name, b.name}]
}

// The one that a variable has is its own. The one in a struct can be in another struct too.
is_shared_slice :: proc(state: ^State, place: Place) -> bool {
	_, at := slice_with(state.env[place.variable].value, place.path)
	return at > 0 || len(place.path) > 0 && value_of_target(state.env[place.variable].value, place.path).kind == .Slice || state.env[place.variable].name == SHARED
}

// f({1, 2, 3}) or f(g(x)), where nobody else has it
is_new_slice :: proc(expression: ^ast.Expr) -> bool {
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Comp_Lit:  return true
	case ^ast.Call_Expr: return name_behind(e) == ""
	}
	return false
}

// It is known what x->f(y) does if it can only be one of the procedures that are used as such a value in here.
execute_one_of_them :: proc(call: ^ast.Call_Expr, procedure: Value, state: ^State, may_write: bool) -> (result: Value, ok: bool) {
	known: [dynamic]^Theorem
	names: [dynamic]string
	all, same := false_formula, make([dynamic]Term)
	for one, i in verifier.values do if one.type == procedure.type && one.theorem != nil {
		append(&known, one.theorem)
		append(&names, fmt.tprintf("'%s'", name_in_file(one.theorem.name)))
		append(&same, equal(procedure.ast, int_const(i64(i + 1))))
		all = or(all, same[len(same)-1])
	}
	if len(known) == 0 do return {}, unsupported(call.pos, "calling '%s', which gets a pointer and could be any procedure,", code_of(call.expr))
	has_to_hold(state, all, call.pos.line, fmt.tprintf("'%s' isn't %s, and no other procedure is known here", code_of(call.expr), strings.join(names[:], " or ")))
	before: [dynamic]State
	results: [dynamic]Value
	for one, i in known[:len(known)-1] {
		others := fork(state, not(same[i]))
		assume(state, same[i])
		append(&results, execute_call(call, state, may_write, one) or_return)
		append(&before, state^)
		state^ = others
	}
	assume(state, same[len(same)-1])
	result = execute_call(call, state, may_write, known[len(known)-1]) or_return
	#reverse for &one, i in before {
		joined := join_states(&one, state^, same[i])
		if joined && result.ast != nil do result, joined = choose(bool_value(same[i]), results[i], result)
		if !joined do return {}, unsupported(call.pos, "calling '%s', which can be several procedures,", code_of(call.expr))
		one.path = either(one.path, state.path)
		state^ = one
	}
	return result, true
}

// c.count += 1 in the callee and nothing else about c: then all other fields of it are as they were.
writes_only_fields :: proc(callee: ^Theorem, param: int) -> ^Changes {
	if param >= len(callee.params) || callee.changes == nil do return nil
	name := callee.params[param].name
	return callee.changes if callee.params[param].type.kind == .Record && callee.changed[name] && !callee.changes.is_whole[name] && !callee.changes.by_another_name[name] && !callee.changes.through[name] else nil
}

find_helper :: proc(name: string) -> ^Theorem { return verifier.helpers_named[name] }

find_any_procedure :: proc(name: string) -> ^Theorem {
	theorem := find_procedure(name)
	return theorem if theorem != nil else find_helper(name)
}

// It has nothing that says what it does, so it is executed right here. All that it needs has to be true at this call.
execute_helper :: proc(original: ^Theorem, call: ^ast.Call_Expr, values: []Value, places: []Maybe(Place), state: ^State, may_write: bool) -> (result: Value, ok: bool) {
	theorem := verifier.theorem
	helper, fits := instance_of(original, values)
	reason := ""
	switch {
	case !fits || !helper.supported: reason = "whose parameters aren't supported,"
	case helper.runs[helper] || helper.runs[theorem] || verifier.inlining > 8: reason = "which has no clauses and calls itself again,"
	case len(helper.params) != len(call.args) || call.ellipsis.kind == .Ellipsis: reason = "with a different number of arguments,"
	case (len(helper.changed) > 0 || len(helper.changed_ghosts) > 0 && len(verifier.heap_columns) > 0) && !may_write: return {}, needs_a_name(call)
	}
	if reason != "" do return {}, unsupported(call.pos, "calling '%s', %s", helper.name, reason)
	check_heap_call(helper, find_helper(plain_name(call.expr)), call) or_return
	nils := pass_variables(helper, call, values, places, state) or_return
	inside := State{path = state.path, abstract = state.abstract, memory = state.memory}
	for argument, i in call.args {
		value := as_type(values[i], helper.params[i].type, argument) or_return
		if value.kind == .Slice do for other, j in call.args[:i] {
			if inside.env[j].value.kind != .Slice || !needs_separation(helper, helper.params[j].name, helper.params[i].name) do continue
			if !known_disjoint(state, other, argument, values[j], values[i], call.pos.line) do return {}, unsupported(call.pos, "calling '%s' with slices that may overlap", helper.name)
		}
		append(&inside.env, Binding{name = helper.params[i].name, value = value, is_of_caller = is_of_caller(helper, i), is_nil = nils[i]})
	}
	inside.path = state.path
	append_named_results(&inside, helper)
	append(&inside.env, ..ghosts_in(state.env[:]))
	outer := verifier.running
	verifier.running = {
		theorem = helper, type_names = helper.type_names, inlining = outer.inlining + 1, entry = with_ghosts(inside.env[:len(helper.params)], ghosts_in(inside.env[:])),
		called_from = outer.called_from if outer.called_from != "" else fmt.tprintf("line %d", line_in_file(call.pos.line)),
	}
	body := helper.lit.body.derived_stmt.(^ast.Block_Stmt)
	states: [dynamic]State
	append(&states, inside)
	states, ok = execute_statements(body.stmts, states, body.pos.offset, body.close.offset)
	for &end in states {
		ok &&= !helper.has_result || has_named_results(helper)
		if ok do ok = finish_return(&end, named_result(helper, end.env[:]) if helper.has_result else {}, body.close.line)
	}
	returned := verifier.returned
	verifier.running = outer
	if !ok {
		if !verifier.is_quiet && verifier.defining == nil do log_line("  %s calls '%s' on line %d, which has no clauses, so it is executed there", theorem.name, helper.name, line_in_file(call.pos.line))
		return
	}
	for used in helper.calls do add_once(&theorem.calls, used)
	state.path = false_formula
	#reverse for way, i in returned {
		is_last := i == len(returned) - 1
		later := make([]Term, len(returned) - 1 - i)
		for &path, j in later do path = returned[i+1+j].path
		is_it := what_separates(way.path, later)
		state.path = either(way.path, state.path)
		state.abstract ||= way.abstract
		if helper.has_result {
			length := result.len
			if !is_last && way.value.len != nil do length = if_then_else(is_it, way.value.len, length)
			memory := way.value.memory
			if !is_last && memory != result.memory do memory = if_then_else(is_it, memory, result.memory) if memory != nil && result.memory != nil else nil
			result = way.value if is_last else Value{type = result.type, ast = if_then_else(is_it, way.value.ast, result.ast), len = length, memory = memory}
		}
		for parameter, j in helper.params do if helper.changed[parameter.name] {
			place, is_variable := places[j].?
			if !is_variable do place, is_variable = place_of(call.args[j], state)
			if !is_variable do continue
			now := as_slice(value_of_target(state.env[place.variable].value, place.path))
			changed := now
			if parameter.type.kind != .Slice do changed = way.env[j].value
			else do change_part(state, &changed, values[j], way.env[j].value)
			now.ast = changed.ast if is_last else if_then_else(is_it, changed.ast, now.ast)
			if helper.resized[parameter.name] do now.len, now.memory = way.env[j].value.len if is_last else if_then_else(is_it, way.env[j].value.len, now.len), new_memory(state)
			change_place(state, place, now, call.pos.line, all_of_argument(place, values[j], helper.resized[parameter.name]))
			if helper.resized[parameter.name] do forget_places_in(state, place.variable, place.path)
		}
		for ghost in ghosts_in(way.env) do if helper.changed_ghosts[ghost.name] {
			outer := &find_ghost(state.env[:], ghost.name).value
			if is_last && strings.has_prefix(ghost.name, "#heap.") do must_be_allowed(state, {column = ghost.name}, call.pos.line)
			outer.ast = ghost.value.ast if is_last else if_then_else(is_it, ghost.value.ast, outer.ast)
		}
	}
	now := make([]Binding, len(helper.params))
	for &binding, i in now do binding = {name = helper.params[i].name, value = coerce(values[i], helper.params[i].type) or_return}
	call_changes(state, call, now, places, helper) or_return
	for way in returned do if a, b := state.memory, way.memory; a != b do state.memory = simplified(if_then_else(less(a, b), b, a)) if a != nil && b != nil else nil
	return result, true
}
