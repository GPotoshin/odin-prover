package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

// What the code may change. It goes by names only, so it can say too much in case of shadowing, never too little.
Changes :: struct {
	names, elements, lengths, is_whole: map[string]bool,
	deep, replaced: map[string]bool, // rows or "s.rows" after rows[y][x] = v, and after rows[y] = {}, where an element gets another slice
	contents, longer, fields, deleted: map[string]bool, // "s.items" after s.items[i] = x, append(&s.items, x), s.items = a and delete(s.items)
	resized: map[string]bool, // the same memory gets longer or shorter, for everybody who has it. With x = y only x has another length.
	through: map[string]bool, // if this is a pointer or a slice, then what is behind it, see other_names()
	by_another_name: map[string]bool,
	behind: map[int]bool, // which variables, by their place in the environment, see add_what_is_behind()
}

// What happens to a field: its elements are written, it gets longer or shorter, or it is another one.
Change :: enum { Elements, Length, All }

written_in :: proc(changes: Changes, record: ^Record, field: int, name: string) -> (how: bit_set[Change]) {
	for list, one in ([Change]map[string]bool{.Elements = changes.contents, .Length = changes.longer, .All = changes.fields}) do for written in list do if strings.has_prefix(written, name) && strings.has_prefix(written[len(name):], ".") {
		its := written[len(name)+1:]
		// With 'using base: Base' b.x = 1 writes b.base.
		if its == record.fields[field].name do how += {one}
		else if find_field(record, its) < 0 && (promoted_by(record, its) < 0 || promoted_by(record, its) == field) do how += {.Elements, .Length, .All}
	}
	return how if record.fields[field].type.kind == .Slice || how == {} else {.Elements, .Length, .All}
}

// Could s.items be another array afterwards, or a longer one?
may_resize_part :: proc(changes: Changes, variable: Binding, path: []Step) -> bool {
	if changes.is_whole[variable.name] do return true
	whole := variable.value
	if path[0].index != nil || whole.kind != .Record do return changes.names[variable.name]
	for written in changes.deleted do if strings.has_prefix(written, fmt.tprintf("%s.", variable.name)) do return true
	how := written_in(changes, whole.record, path[0].field, variable.name)
	return how != {} if len(path) > 1 else how & {.Length, .All} != {}
}

// The fields that nobody writes stay as they were, and a slice stays the same memory if only its elements are written.
with_old_fields :: proc(state: ^State, after, before: Value, changes: Changes, name: string, memory: Term, is_value := false) -> Value {
	after := after
	for _, i in before.record.fields {
		old, new := get_field(before, i), get_field(after, i)
		how := written_in(changes, before.record, i, name)
		if is_value do how -= {.All}
		switch {
		case how == {}: new = old
		case how == {.Elements}:
			if only_deep(changes, fmt.tprintf("%s.%s", name, before.record.fields[i].name), old) do new = old // see tables_written()
			else do new.len, new.memory = old.len, old.memory
		case fmt.tprintf("%s.%s", name, before.record.fields[i].name) in changes.deleted: new.memory = int_const(GIVEN_BACK)
		case .All not_in how: if memory != nil do assume(state, less(memory, new.memory)) // see note_write()
		case: continue
		}
		after = with_change(after, {{field = i}}, new)
	}
	return after
}

find_changes :: proc(changes: ^Changes, node: ^ast.Node, follows := true) {
	if node == nil do return
	for part in nodes_in(node) do #partial switch n in part.derived {
	case ^ast.Assign_Stmt:
		for lhs in n.lhs {
			target := strip_parens(lhs)
			for whole := target; len(verifier.heap_columns) > 0; { // x.at.y = 1 is a change of the column 'at'
				written := ""
				#partial switch e in whole.derived_expr {
				case ^ast.Selector_Expr: whole, written = strip_parens(e.expr), e.field.name
				case ^ast.Index_Expr:    whole, written = strip_parens(e.expr), "#cells"
				}
				if written == "" do break
				is_column := false
				for c in verifier.heap_columns do if c.field == written do changes.names[c.name], is_column = true, true
				if is_column && written != "#cells" && !is_field_in_column(written) do break
			}
			is_elem, is_behind, is_inside, was_index, is_deep := false, false, false, false, false
			field := ""
			for {
				if index, is_index := target.derived_expr.(^ast.Index_Expr); is_index {
					is_elem, is_deep, was_index, field = true, is_elem, true, ""
					target = strip_parens(index.expr)
				} else if selector, is_selector := target.derived_expr.(^ast.Selector_Expr); is_selector {
					is_inside, was_index, field = was_index, false, selector.field.name
					target = strip_parens(selector.expr)
				} else if whole, is_whole := target.derived_expr.(^ast.Deref_Expr); is_whole do target, is_behind = strip_parens(whole.expr), true
				else do break
			}
			if name := plain_name(target); name != "" {
				changes.names[name] = true
				if field == "" do changes.is_whole[name] = true
				else if is_inside do changes.contents[fmt.aprintf("%s.%s", name, field)] = true
				else {
					changes.fields[fmt.aprintf("%s.%s", name, field)] = true
					delete_key(&changes.deleted, fmt.tprintf("%s.%s", name, field)) // it has something else now
				}
				if is_elem do changes.elements[name] = true
				if is_elem do (&changes.deep if is_deep else &changes.replaced)[fmt.aprintf("%s.%s", name, field) if field != "" else name] = true
				if field == "" && !is_elem do changes.lengths[name] = true
				if field == "" && !is_elem && is_behind do changes.resized[name] = true
			}
		}
	case ^ast.Using_Stmt: for used in n.list { // x = 1 can be v.x = 1 after it
		name := root_name(used)
		changes.names[name], changes.elements[name], changes.is_whole[name], changes.by_another_name[name], changes.replaced[name] = true, true, true, true, true
	}
	case ^ast.Call_Expr:
		name := plain_name(n.expr)
		built_in := built_in_called(n)
		if built_in == "delete" do if root, field := field_behind(n.args[0]); field != "" {
			changes.names[root], changes.elements[root], changes.longer[field], changes.deleted[field], changes.replaced[field] = true, true, true, true, true
		}
		if node := new_heap_node(n); node != nil do for c in verifier.heap_columns do if strings.has_prefix(c.name, heap_column(node, "")) do changes.names[c.name] = true
		if built_in != "" && !changes_the_first(built_in) do continue
		if slice.contains(CHANGES_THE_LENGTH, built_in) && len(n.args) > 0 do changes.lengths[name_behind(n.args[0])], changes.resized[name_behind(n.args[0])] = true, true
		callee := find_any_procedure(name) if !is_declared_in(verifier.theorem, name) else nil
		if callee != nil do for ghost, is_changed in callee.changed_ghosts do if is_changed do changes.names[ghost], changes.is_whole[ghost] = true, true
		members := called_by(n, nil) if callee == nil && built_in == "" && !is_declared_in(verifier.theorem, name) else nil // of a group like math.exp
		if verifier.theorem.trusted && callee == nil do for arg in n.args do for ident in find_all(arg, ^ast.Ident) {
			changes.names[ident.name], changes.elements[ident.name], changes.is_whole[ident.name], changes.replaced[ident.name], changes.deep[ident.name] = true, true, true, true, true
		}
		for arg, i in n.args {
			arg_name, field := name_behind(arg), ""
			no_member_writes := len(members) > 0
			for member in members do no_member_writes &&= member.supported && len(member.changed_ghosts) == 0 && (i >= len(member.params) || !member.changed[member.params[i].name])
			if no_member_writes do continue
			if arg_name == "" do arg_name, field = field_behind(arg)
			if arg_name == "" && is_same_place_as(arg, root_name(arg)) do arg_name = root_name(arg)
			if arg_name == "" || callee == nil && (i > 0 && (built_in == "copy" || changes.lengths[name_behind(n.args[0])]) || basic_type(name) != nil) || callee != nil && i < len(callee.params) && !callee.changed[callee.params[i].name] do continue
			changes.names[arg_name], changes.elements[arg_name] = true, true
			key := field if field != "" else arg_name
			is_known := callee != nil && callee.changes != nil && i < len(callee.params) && !callee.resized[callee.params[i].name] && !callee.changes.by_another_name[callee.params[i].name]
			_, is_element := strip_parens(arg).derived_expr.(^ast.Index_Expr)
			if !(is_known && (is_element || !callee.changes.replaced[callee.params[i].name]) || is_element && built_in == "copy") do changes.replaced[key] = true
			if is_element || !is_known || callee.changes.deep[callee.params[i].name] do changes.deep[key] = true
			if field != "" {
				is_slice := callee != nil && i < len(callee.params) && callee.params[i].type.kind == .Slice
				if built_in != "delete_key" && built_in != "copy" && built_in != "" || is_slice && callee.resized[callee.params[i].name] do changes.longer[field] = true
				else if built_in == "copy" || is_slice do changes.contents[field] = true
				else do changes.fields[field] = true
				continue
			}
			its := writes_only_fields(callee, i) if callee != nil && name_behind(arg) != "" else nil
			if its != nil && callee.only_elements[callee.params[i].name] do its = new_clone(Changes{contents = its.contents, deep = its.deep, replaced = its.replaced, longer = its.longer, deleted = its.deleted})
			if its == nil do changes.is_whole[arg_name] = true
			else do for lists in ([6][2]^map[string]bool{{&its.contents, &changes.contents}, {&its.deep, &changes.deep}, {&its.replaced, &changes.replaced}, {&its.longer, &changes.longer}, {&its.fields, &changes.fields}, {&its.deleted, &changes.deleted}}) {
				for written in lists[0] do if name := callee.params[i].name; strings.has_prefix(written, name) && strings.has_prefix(written[len(name):], ".") do lists[1][fmt.aprintf("%s%s", arg_name, written[len(name):])] = true
			}
			if callee != nil && i < len(callee.params) && callee.resized[callee.params[i].name] do changes.lengths[arg_name], changes.resized[arg_name] = true, true
		}
	}
	for ghost in verifier.theorem.ghosts do if ghost.offset >= node.pos.offset && ghost.offset < node.end.offset {
		for clause in ghost.clauses do if clause.type == .Ghost && !clause.is_new do changes.names[clause.target], changes.is_whole[clause.target] = true, true
	}
	if follows do follow_other_names(changes)
}

// p.count += 1, p^ = {} or a call with p that does something like this, however far away
writes_through :: proc(lit: ^ast.Proc_Lit, name: string) -> bool {
	seen := make(map[Parameter]bool, context.temp_allocator)
	is_one := is_written(lit, name, &seen)
	if verifier.calls_are_complete && !is_one do for other in seen do verifier.written[other] = false // it has looked everywhere
	return is_one
}

Parameter :: struct {
	lit: ^ast.Proc_Lit,
	name: string,
	is_value: bool, // t := s for an 's: State', so t.count = 1 is only about the copy, and t.items[0] = 1 isn't
}

is_given_by_value :: proc(lit: ^ast.Proc_Lit, name: string) -> bool {
	if lit.type.params != nil do for field in lit.type.params.list do for param in field.names do if plain_name(param) == name && field.type != nil {
		declared := find_declaration(plain_name(field.type))
		if declared == nil do return basic_type(plain_name(field.type)) != nil
		_, is_struct := declared.derived_expr.(^ast.Struct_Type)
		return is_struct
	}
	return false
}

// Only for code where the names are the ones of the text already.
known_local_names :: proc(lit: ^ast.Proc_Lit) -> Local_Names {
	if lit not_in verifier.local_names do verifier.local_names[lit] = local_names(lit)
	return verifier.local_names[lit]
}

is_written :: proc(lit: ^ast.Proc_Lit, name: string, seen: ^map[Parameter]bool, is_value := false) -> (is_one: bool) {
	if lit.body == nil do return false
	is_value := is_value || is_given_by_value(lit, name)
	me := Parameter{lit, name, is_value}
	if seen[me] do return false
	if known, is_known := verifier.written[me]; is_known do return known
	seen[me] = true
	defer if is_one && verifier.calls_are_complete do verifier.written[me] = true
	for other in other_names(lit) do if other.of == name && is_written(lit, other.name, seen, is_value && other.is_copy) do return true
	for node in nodes_in(lit.body) do #partial switch n in node.derived {
	case ^ast.Assign_Stmt: for lhs in n.lhs do if (plain_name(lhs) != name || is_package_variable(name)) && root_name(lhs) == name {
		field, is_field := strip_parens(lhs).derived_expr.(^ast.Selector_Expr)
		if !(is_value && is_field && plain_name(field.expr) == name) do return true
	}
	case ^ast.Unary_Expr: if n.op.kind == .And && is_package_variable(name) && root_name(n.expr) == name do return true
	case ^ast.Range_Stmt: // for &x in s.items
		if len(n.vals) > 0 && n.vals[0] != nil do if address, is_address := n.vals[0].derived_expr.(^ast.Unary_Expr); is_address && address.op.kind == .And && plain_name(n.expr) == "" && root_name(n.expr) == name do return true
	case ^ast.Using_Stmt:  for used in n.list do if root_name(used) == name && changes_unknown_names(lit) do return true
	case ^ast.Call_Expr:
		built_in := built_in_called(n)
		if changes_the_first(built_in) && len(n.args) > 0 && is_same_place_as(n.args[0], name) do return true
		if (changes_the_first(built_in) || built_in == "delete") && len(n.args) > 0 && is_field_of(n.args[0], name) do return true
		if root := root_name(n.expr); root != "" && root in known_local_names(lit) { // it can be any procedure
			for arg in n.args do if is_same_place_as(arg, name) do return true
			continue
		}
		for callee in called_by(n, nil) {
			names: [dynamic]string
			if callee.lit.type.params != nil do for field in callee.lit.type.params.list do for param in field.names do append(&names, plain_name(param))
			for variable in callee.variables do append(&names, variable)
			for arg, i in n.args do if i < len(names) && (is_same_place_as(arg, name) || is_field_of(arg, name)) && is_written(callee.lit, names[i], seen) do return true
		}
	}
	return false
}

CHANGES_THE_LENGTH := []string{"append", "pop", "clear", "ordered_remove", "unordered_remove", "remove_range", "inject_at", "assign_at", "resize", "reserve", "shrink", "pop_front"}
CAN_MOVE := []string{"append", "inject_at", "assign_at", "resize", "reserve", "shrink"} // to other memory
changes_the_first :: proc(built_in: string) -> bool { return built_in == "copy" || built_in == "delete_key" || slice.contains(CHANGES_THE_LENGTH, built_in) }

find_loops :: proc(body: ^ast.Stmt) -> []^ast.Stmt {
	loops: [dynamic]^ast.Stmt
	for node in nodes_in(body) do #partial switch loop in node.derived {
	case ^ast.For_Stmt:   append(&loops, loop)
	case ^ast.Range_Stmt: append(&loops, loop)
	}
	return loops[:]
}

find_procedure :: proc(name: string) -> ^Theorem { return verifier.procs_named[name] }

set_procedures :: proc(procs: []^Theorem) {
	verifier.procs = procs
	clear(&verifier.procs_named)
	for theorem in procs do if theorem.key not_in verifier.procs_named do verifier.procs_named[theorem.key] = theorem
}

identifier_expression :: proc(name: string) -> ^ast.Expr {
	ident := new(ast.Ident)
	ident.name = name
	ident.derived_expr = ident
	return ident
}

name_of_identifier :: proc(expression: ^ast.Expr) -> (name: string, ok: bool) {
	if name = plain_name(expression); name != "" do return name, true
	return {}, unsupported(expression.pos, "anything but a plain name here")
}

plain_name :: proc(expression: ^ast.Expr) -> string {
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Ident: return e.name
	case ^ast.Poly_Type: return e.type.name if e.specialization == nil else ""
	}
	return ""
}

strip_parens :: proc(expression: ^ast.Expr) -> ^ast.Expr {
	expression := expression
	for {
		paren, is_paren := expression.derived_expr.(^ast.Paren_Expr)
		if !is_paren do return expression
		expression = paren.expr
	}
}

execute_statements :: proc(stmts: []^ast.Stmt, states: [dynamic]State, from, to: int) -> (out: [dynamic]State, ok: bool) {
	out = states
	position := from
	for statement in stmts {
		execute_ghosts(out, position, statement.pos.offset) or_return
		if len(out) == 0 do break
		first := len(verifier.exits)
		out = execute_statement(statement, out) or_return
		execute_exits(first) or_return
		if len(out) > MOST_WAYS do out = with_fewer_states(out)
		position = statement.end.offset
	}
	execute_ghosts(out, position, to) or_return
	return out, true
}

execute_ghosts :: proc(states: [dynamic]State, from, to: int) -> (ok: bool) {
	if verifier.defining != nil do return true
	if question, is_asked := verifier.question.?; is_asked && question.offset >= from && question.offset < to && !verifier.is_quiet && verifier.inlining == 0 {
		for &state in states do ask_here(question, &state) or_return
	}
	for ghost in verifier.theorem.ghosts {
		if ghost.offset < from || ghost.offset >= to do continue
		for clause in ghost.clauses do if !clause.is_off do for &state in states {
			if clause.type == .Label {
				append(&state.labels, Label{clause.target, slice.clone(state.env[:])})
				continue
			}
			if clause.type == .Ghost {
				assign_ghost(clause, &state) or_return
				continue
			}
			scope := scope_of(&state)
			condition := evaluate_clause(clause, &scope, is_claimed = clause.type != .Use) or_return
			if clause.type != .Use do must_be_true(&state, condition, clause.prop.line, {kind = .Assert, clause = clause.text}, verifier.clause_has_facts)
			if clause.type == .Assert do note_use(.Assert, slice.clone([]Clause{clause}), scope, clause.prop.line)
			assume(&state, condition)
		}
	}
	return true
}

scope_of :: proc(state: ^State) -> Scope {
	return {theorem = verifier.theorem, env = state.env[:], old = verifier.entry, labels = state.labels[:], known = state.path}
}

execute_statement :: proc(statement: ^ast.Stmt, states: [dynamic]State) -> (out: [dynamic]State, ok: bool) {
	if is_too_late() do return
	if len(states) == 0 do return states, true // nobody gets here
	depth := len(states[0].env)
	if label := label_of(statement); label != "" do for &state in states do append(&state.labels, Label{label, slice.clone(state.env[:])}) // at(x, label)
	#partial switch s in statement.derived_stmt {
	case ^ast.If_Stmt, ^ast.Block_Stmt: if label_of(statement) != "" {
		target := add_jump_target(depth, statement, .Block)
		defer pop(&verifier.jump_targets)
		out = execute_unlabelled(statement, states) or_return
		append(&out, ..target.broken[:])
		return out, true
	}
	}
	return execute_unlabelled(statement, states)
}

execute_unlabelled :: proc(statement: ^ast.Stmt, states: [dynamic]State) -> (out: [dynamic]State, ok: bool) {
	depth := len(states[0].env)
	#partial switch s in statement.derived_stmt {
	case ^ast.Empty_Stmt: return states, true
	case ^ast.Block_Stmt:
		from, to := s.open.offset, s.close.offset
		if s.uses_do do from, to = s.pos.offset, s.pos.offset
		outer := verifier.block_depth
		verifier.block_depth = depth
		defer verifier.block_depth = outer
		out = execute_statements(s.stmts, states, from, to) or_return
		return leave_scope(out, depth)
	case ^ast.If_Stmt:
		before := states
		if s.init != nil do before = execute_statement(s.init, before) or_return
		then_states, else_states: [dynamic]State
		for state in before {
			state := state
			condition := evaluate_outer(s.cond, &state, true) or_return
			if condition.kind != .Bool do return {}, unsupported(s.cond.pos, "this condition")
			append(&else_states, fork(&state, not(condition.ast)))
			assume(&state, condition.ast)
			append(&then_states, state)
		}
		out = execute_statement(s.body, then_states) or_return
		if s.else_stmt != nil do else_states = execute_statement(s.else_stmt, else_states) or_return
		append(&out, ..else_states[:])
		return leave_scope(out, depth)
	case ^ast.When_Stmt:
		condition := evaluate_kind(s.cond, &states[0], .Bool) or_return
		value := simplified(condition.ast)
		execute_chosen :: proc(chosen: ^ast.Stmt, states: [dynamic]State) -> (out: [dynamic]State, ok: bool) {
			if chosen == nil || len(states) == 0 do return states, true
			block, is_block := chosen.derived_stmt.(^ast.Block_Stmt)
			if !is_block do return execute_statement(chosen, states)
			return execute_statements(block.stmts, states, block.open.offset, block.close.offset)
		}
		if value == true_formula || value == false_formula do return execute_chosen(s.body if value == true_formula else s.else_stmt, states)
		// 'when ODIN_DEBUG' is another one in each build, so both of them have to be right.
		others: [dynamic]State
		for &state in states {
			append(&others, fork(&state, not(value)))
			assume(&state, value)
		}
		out = execute_chosen(s.body, states) or_return
		others = execute_chosen(s.else_stmt, others) or_return
		append(&out, ..others[:])
		for state in out do if len(state.env) != depth do return {}, unsupported(s.pos, "a declaration in a 'when' that depends on the build")
		return out, true
	case ^ast.Switch_Stmt:
		before := states
		if s.init != nil do before = execute_statement(s.init, before) or_return
		out = execute_switch(s, before) or_return
		return leave_scope(out, depth)
	case ^ast.Type_Switch_Stmt:
		out = execute_type_switch(s, states) or_return
		return leave_scope(out, depth)
	case ^ast.For_Stmt:
		out = execute_loop(s, states) or_return
		return leave_scope(out, depth)
	case ^ast.Range_Stmt:
		if s.init != nil do break
		out = execute_range_loop(s, states) or_return
		return leave_scope(out, depth)
	case ^ast.Branch_Stmt:
		if s.tok.kind == .Break || s.tok.kind == .Continue || s.tok.kind == .Fallthrough {
			is_there := jump(states, s.tok.kind, s.label) or_return
			return nil, is_there || unsupported(s.pos, "'%s' here", s.tok.text)
		}
	case ^ast.Using_Stmt:
		for used in s.list do for &state in states do use_fields(used, &state) or_return
		return states, true
	case ^ast.Return_Stmt:
		for &state in states do execute_return(&state, s.results, s.pos.line) or_return
		return nil, true
	case ^ast.Expr_Stmt:
		if is_exit(s.expr) {
			for &state in states do evaluate_results(s.expr, &state, ANY_NUMBER) or_return
			return states, true
		}
		call, is_call := strip_parens(s.expr).derived_expr.(^ast.Call_Expr)
		if !is_call do break
		if directive, ok := call.expr.derived_expr.(^ast.Basic_Directive); ok && directive.name == "assert" && len(call.args) == 1 {
			// It is about the program and not about this path, so nothing that is known here helps.
			anywhere := State{path = true_formula, env = states[0].env}
			condition := evaluate_kind(call.args[0], &anywhere, .Bool) or_return
			must_be_true(&anywhere, condition.ast, call.pos.line, step(fmt.tprintf("%s doesn't hold", quoted(call))))
			return states, true
		}
		if name := plain_name(call.expr); (name == "unreachable" || name == "panic") && find_procedure(name) == nil {
			for &state in states do must_be_true(&state, false_formula, call.pos.line, step(fmt.tprintf("%s() is reached", name)))
			return nil, true
		}
		for &state in states do execute_call(call, &state, true) or_return
		return states, true
	case ^ast.Defer_Stmt:
		if deleted := deleted_by(s.stmt); deleted != "" {
			if lookup_position(states[0].env[:], deleted) < max(len(verifier.theorem.params), verifier.block_depth) do return {}, unsupported(s.pos, "%s of something that isn't declared in this block", quoted(s))
			for binding in states[0].env do if binding.later != nil do for used in find_all(binding.later, ^ast.Ident) do if used.name == deleted {
				return {}, not_verified(s.pos.line, "'%s' is deleted before the defer on line %d uses it", deleted, line_in_file(binding.later.pos.line))
			}
			return states, true
		}
		// It stands between the variables, so it sees the ones above it, and leave_scope() finds it before they are gone.
		for &state in states do append(&state.env, Binding{name = "#defer", value = bool_value(true_formula), later = s.stmt})
		return states, true
	case ^ast.Value_Decl:
		if s.is_using || len(s.attributes) > 0 do break
		gets_results := len(s.values) == 1 && len(s.names) > 1 && s.type == nil
		if len(s.values) != 0 && len(s.values) != len(s.names) && !gets_results do return {}, unsupported(s.pos, "a declaration with a different number of names and values")
		for &state in states {
			values, are_copies := make([]Value, len(s.names)), make([]bool, len(s.names))
			if gets_results {
				values = evaluate_results(s.values[0], &state, len(s.names)) or_return
				if values[0].type != nil && has_map(values[0].type) && !is_new_map(s.values[0], nil) { // x, ok := structs[key]
					are_copies[0] = is_only_looked_at(plain_name(s.names[0]), state.env[:])
					if !are_copies[0] do must_be_only_one(s.values[0], values[0]) or_return
				}
			} else do for &value, i in values {
				is_new := false
				if len(s.values) != 0 do is_new = is_make(s.values[i])
				type: ^Type
				if s.type != nil do type = read_type(s.type, s.pos) or_return
				if len(s.values) != 0 && s.is_mutable {
					other, is_other := another_name(plain_name(s.names[i]), s.values[i], &state) or_return
					if is_other && type != nil && type != other.type do return {}, unsupported(s.pos, "%s as a '%s', when it is a '%s',", quoted(s.values[i]), text_of_type(type), text_of_type(other.type))
					value = other
					if is_other do continue
				}
				switch {
				case len(s.values) == 0: value = zero(type)
				case is_undefined(s.values[i]):
					if type == nil || has_inside(type, {.Pointer, .Slice, .Map, .Union, .Unknown, .Procedure, .String}) do return {}, unsupported(s.pos, "--- for anything but numbers and what is made of them")
					value = fresh(&state, plain_name(s.names[i]), type)
				case s.type != nil:      value = evaluate_as(s.values[i], &state, type, len(s.values) == 1) or_return
				case:                    value = evaluate_outer(s.values[i], &state, len(s.values) == 1) or_return
				}
				is_new ||= len(s.values) == 0
				if len(s.values) != 0 && value.type != nil && value.kind == .Slice {
					#partial switch _ in without_exit(s.values[i]).derived_expr {
					case ^ast.Call_Expr, ^ast.Comp_Lit: is_new = true
					}
				}
				if (type != nil && type.kind == .Slice || value.type != nil && value.kind == .Slice) && !is_new do return {}, unsupported(s.pos, "a slice of something that isn't a variable")
				if without_type(value) do return {}, unsupported(s.pos, "nil or an enum value without a type")
				if len(s.values) != 0 && value.type != nil && has_map(value.type) && !is_new_map(s.values[i], nil) {
					are_copies[i] = is_only_looked_at(plain_name(s.names[i]), state.env[:])
					if !are_copies[i] do must_be_only_one(s.values[i], value) or_return
				}
				if len(s.values) != 0 && s.is_mutable do value = with_default_type(value, s.values[i]) or_return
			}
			for name, i in s.names do append(&state.env, Binding{name = name_of_identifier(name) or_return, value = values[i], is_copy = are_copies[i]})
		}
		return states, true
	case ^ast.Assign_Stmt:
		for &state in states do execute_assign(s, &state) or_return
		return states, true
	}
	return {}, unsupported(statement.pos, quoted(statement))
}

// 'x: int = ---' can be any number until it is written.
is_undefined :: proc(value: ^ast.Expr) -> bool { _, is_one := value.derived_expr.(^ast.Undef); return is_one }

// a in 'defer delete(a)'. What is freed can't be used after that, and nobody else has it: a pointer could still be somewhere.
deleted_by :: proc(statement: ^ast.Stmt) -> string {
	expression := statement.derived_stmt.(^ast.Expr_Stmt) or_else nil
	if expression == nil do return ""
	call, is_call := strip_parens(expression.expr).derived_expr.(^ast.Call_Expr)
	if !is_call || len(call.args) != 1 do return ""
	switch built_in_called(call) {
	case "delete": return plain_name(call.args[0])
	case "free":
		result := verifier.theorem.result.type
		if verifier.block_depth <= len(verifier.theorem.params) + len(verifier.theorem.results) + 1 && (result == nil || !has_inside(result, {.Pointer, .Union})) do return plain_name(call.args[0])
	}
	return ""
}

// The cases of a switch. 'enter' says how a state gets into one, with a condition that isn't true for the state after that. What has no
// case is in 'rest'.
execute_cases :: proc(statement, body: ^ast.Stmt, states: [dynamic]State, data: ^$T, enter: proc(data: ^T, clause: ^ast.Case_Clause, state: ^State, i: int) -> (State, bool)) -> (out, rest: [dynamic]State, ok: bool) {
	block := body.derived_stmt.(^ast.Block_Stmt)
	depth := len(states[0].env)
	outer := verifier.block_depth
	verifier.block_depth = depth
	defer verifier.block_depth = outer
	target := add_jump_target(depth, statement, .Switch)
	defer pop(&verifier.jump_targets)
	fallen := make([][dynamic]State, len(block.stmts) + 1) // into this one, from the one above
	if len(block.stmts) > 0 do execute_ghosts(states, block.pos.offset, block.stmts[0].pos.offset) or_return
	rest = states
	default := len(block.stmts)
	for round in 0..=len(block.stmts) {
		i := default if round == len(block.stmts) else round
		if i == len(block.stmts) do break
		clause := block.stmts[i].derived_stmt.(^ast.Case_Clause) or_return
		if len(clause.list) == 0 && round < len(block.stmts) {
			default = i
			continue
		}
		taken: [dynamic]State
		for &state, j in rest do append(&taken, enter(data, clause, &state, j) or_return)
		if len(clause.list) == 0 do rest = {}
		append(&taken, ..fallen[i][:])
		if len(taken) == 0 do continue
		to := block.close.offset if i + 1 == len(block.stmts) else block.stmts[i+1].pos.offset
		taken = execute_statements(clause.body, taken, clause.terminator.pos.offset, to) or_return
		taken = leave_scope(taken, depth) or_return
		append(&out, ..taken[:])
		fallen[i + 1], target.fallen = target.fallen, {}
		if len(fallen[i + 1]) > 0 && i == default && i + 1 < len(block.stmts) do return {}, {}, unsupported(clause.pos, "a 'fallthrough' out of a 'case:' that isn't the last one")
	}
	append(&out, ..target.broken[:])
	return out, rest, true
}

execute_switch :: proc(statement: ^ast.Switch_Stmt, states: [dynamic]State) -> (out: [dynamic]State, ok: bool) {
	Switch :: struct {
		values: []Value,
		covered: map[string]bool,
	}
	data: Switch
	enumeration: ^Enumeration
	if statement.cond != nil {
		data.values = make([]Value, len(states))
		for &state, i in states do data.values[i] = evaluate_outer(statement.cond, &state, false) or_return
		if data.values[0].kind == .Enum do enumeration = data.values[0].enumeration
	}
	rest: [dynamic]State
	out, rest = execute_cases(statement, statement.body, states, &data, proc(data: ^Switch, clause: ^ast.Case_Clause, state: ^State, i: int) -> (inside: State, ok: bool) {
		if len(clause.list) == 0 do return state^, true
		matches := false_formula
		for expression in clause.list {
			if range, is_range := strip_parens(expression).derived_expr.(^ast.Binary_Expr); is_range && data.values != nil && (range.op.kind == .Range_Full || range.op.kind == .Range_Half) {
				low, high := evaluate(range.left, state) or_return, evaluate(range.right, state) or_return
				from, from_ok := binary(.Lt_Eq, low, data.values[i])
				to, to_ok := binary(.Lt_Eq if range.op.kind == .Range_Full else .Lt, data.values[i], high)
				if !from_ok || !to_ok do return {}, unsupported(expression.pos, "a case of this type")
				matches = or(matches, and(from.ast, to.ast))
				continue
			}
			value := evaluate(expression, state) or_return
			if data.values != nil {
				#partial switch e in expression.derived_expr {
				case ^ast.Implicit_Selector_Expr: data.covered[e.field.name] = true
				case ^ast.Selector_Expr:          data.covered[e.field.name] = true
				}
				comparable: bool
				value, comparable = compare(state, .Cmp_Eq, data.values[i], as_case(value, data.values[i].type))
				if !comparable do return {}, unsupported(expression.pos, "a case of this type")
			}
			if value.kind != .Bool do return {}, unsupported(expression.pos, "a case that isn't a condition")
			matches = or(matches, value.ast)
		}
		inside = fork(state, matches)
		assume(state, not(matches))
		return inside, true
	}) or_return
	if len(rest) == 0 || enumeration == nil || statement.partial {
		append(&out, ..rest[:])
		return out, true
	}
	for member in enumeration.members do if !data.covered[member] do return {}, unsupported(statement.pos, "a switch without '.%s'", member)
	return out, true
}

jump :: proc(states: [dynamic]State, how: tokenizer.Token_Kind, label: ^ast.Expr) -> (is_there, ok: bool) {
	name := plain_name(label) if label != nil else ""
	#reverse for target in verifier.jump_targets {
		if name != "" && target.label != name || target.kind == .Block && name == "" || how == .Continue && target.kind != .Loop || how == .Fallthrough && target.kind != .Switch do continue
		left := leave_scope(states, target.depth) or_return
		append(&target.broken if how == .Break else &target.continued if how == .Continue else &target.fallen, ..left[:])
		return true, true
	}
	return false, true
}

/*
x := f() or_return goes on with the other results of f if the last one is fine. If it isn't, a copy of the state stops exactly there, wherever in the
statement that is, and leaves when the statement is over.
*/
Exit :: struct {
	operator: ^ast.Expr,
	state: State,
	status: Value,
}

is_exit :: proc(expression: ^ast.Expr) -> bool { return without_exit(expression) != strip_parens(expression) }

// f() in f() or_return
without_exit :: proc(expression: ^ast.Expr) -> ^ast.Expr {
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Or_Return_Expr: return strip_parens(e.expr)
	case ^ast.Or_Branch_Expr: return strip_parens(e.expr)
	}
	return strip_parens(expression)
}

execute_exits :: proc(first: int) -> (ok: bool) {
	theorem := verifier.theorem
	for i in first..<len(verifier.exits) {
		exit := verifier.exits[i]
		if branch, is_branch := exit.operator.derived_expr.(^ast.Or_Branch_Expr); is_branch {
			states: [dynamic]State
			append(&states, exit.state)
			is_there := jump(states, .Break if branch.token.kind == .Or_Break else .Continue, branch.label) or_return
			if !is_there do return unsupported(exit.operator.pos, quoted(exit.operator))
			continue
		}
		// The other results are what their names are at this moment.
		last := max(len(theorem.results) - 1, 0)
		if !theorem.has_result || len(theorem.results) > 1 && !theorem.has_names do return unsupported(exit.operator.pos, "or_return in a procedure with these results")
		result, matches := coerce(exit.status, theorem.results[last].type if len(theorem.results) > 0 else theorem.result.type)
		if !matches do return unsupported(exit.operator.pos, "returning this as the last result")
		if has_named_results(theorem) {
			change_variable(&exit.state, len(theorem.params) + last, result)
			result = named_result(theorem, exit.state.env[:])
		}
		finish_return(&exit.state, result, exit.operator.pos.line) or_return
	}
	resize(&verifier.exits, first)
	return true
}

execute_return :: proc(state: ^State, results: []^ast.Expr, line: int) -> (ok: bool) {
	theorem := verifier.theorem
	result: Value
	switch {
	case len(results) == 1 && len(theorem.results) > 1:
		values := evaluate_results(results[0], state, len(theorem.results)) or_return
		for &value, i in values {
			value, ok = coerce(value, theorem.results[i].type)
			if !ok do return unsupported(results[0].pos, "returning values of other types")
		}
		result = make_struct(theorem.result.type, values)
	case len(results) == 1 && theorem.has_result: result = evaluate_returned(results[0], state, theorem.result.type, true) or_return
	case len(results) == len(theorem.results) && len(results) > 1:
		values := make([]Value, len(results))
		for value, i in results do for other in results[:i] do if name := plain_name(value); name != "" && name != "nil" && name == plain_name(other) && has_map(theorem.results[i].type) {
			return unsupported(value.pos, "returning '%s' two times, when it has a map in it", name)
		}
		ncalls := 0
		for value in results do ncalls += int(!is_fixed(value))
		for &value, i in values do value = evaluate_returned(results[i], state, theorem.results[i].type, ncalls == 1) or_return
		result = make_struct(theorem.result.type, values)
	case len(results) == 0 && has_named_results(theorem):
		for binding in state.env[len(theorem.params):][:max(len(theorem.results), 1)] do if place, is_place := binding.value.special.(^Place); is_place && !(place.is_new && len(place.path) == 0) {
			return not_verified(line, "'%s' is a part of a variable here, so it can't be returned", binding.name)
		}
		result = named_result(theorem, state.env[:])
	case len(results) != 0 || theorem.has_result: return not_verified(line, "the wrong number of values is returned")
	}
	return finish_return(state, result, line)
}

finish_return :: proc(state: ^State, result: Value, line: int) -> (ok: bool) {
	theorem := verifier.theorem
	// What is returned is known before anything that was deferred is done.
	for binding, i in state.env do if binding.later != nil {
		if result.type != nil && has_inside(result.type, {.Slice, .Pointer}) do for other in state.env[i:] do if other.later != nil {
			changes: Changes
			find_changes(&changes, other.later)
			if len(changes.elements) > 0 || len(changes.lengths) > 0 do return unsupported(other.later.pos, "a 'defer' that could change the slice that is returned")
		}
		states: [dynamic]State
		state.result = result
		append(&states, state^)
		states = leave_scope(states, i) or_return
		for &one in states do finish_return(&one, one.result, line) or_return
		return true
	}
	if verifier.defining == nil {
		if result.type != nil do must_outlive_return(state, result, line, "the result") or_return
		for param, i in theorem.params do if theorem.changed[param.name] && param.type.kind != .Slice do must_outlive_return(state, state.env[i].value, line, fmt.tprintf("'%s'", param.name), writes_only_fields(theorem, i)) or_return
	}
	if verifier.defining != nil || verifier.inlining > 0 {
		append(&verifier.returned, Returned{state.path, result, state.env[:], state.abstract, state.memory})
		return true
	}
	env := with_ghosts(state.env[:len(theorem.params)], ghosts_in(state.env[:]))
	scope := Scope{theorem = theorem, env = env, old = verifier.entry, result = new_clone(result), known = state.path}
	if verifier.eventual != nil do if is_this, ok := compare(state, .Cmp_Eq, verifier.eventual^, result); ok do assume(state, is_this.ast)
	for clause in theorem.spec.clauses do if clause.type == .Ensures {
		condition := evaluate_clause(clause, &scope, is_claimed = true) or_return
		add_checks(state, condition, line, {kind = .Return, clause = clause.text}, env, result, verifier.clause_has_facts)
	}
	for function in functions_in_clauses(&scope, is_after = true, is_relied_on = false) do must_be_pure(state, function, line, "the clauses call a procedure in what is returned, so it has to be one that changes nothing")
	note_use(.Ensures, theorem.spec.clauses[:], scope, line)
	if theorem.has_result do for broken in type_invariants(result) do add_checks(state, broken.condition, line, {kind = .Return, clause = broken.clause.text, whose = broken.type}, env, result)
	for param in env do if theorem.changed[param.name] && param.value.kind == .Record do for broken in type_invariants(param.value) {
		add_checks(state, broken.condition, line, {kind = .Return, clause = broken.clause.text, whose = fmt.tprintf("%s for '%s'", broken.type, param.name)}, env, result)
	}
	return true
}

// A slice that is returned, or a string with the same memory, belongs to the caller. So nobody else may have it: only a new one from make
// or from a call, a local one, or nil. Clauses only say what is in it, so they can also be proved for a part of a parameter, but there is no
// rule for a call of that, see returns_a_part().
evaluate_returned :: proc(expression: ^ast.Expr, state: ^State, type: ^Type, may_write: bool) -> (value: Value, ok: bool) {
	source, is_text := inside_of_text(expression)
	_, is_call := source.derived_expr.(^ast.Call_Expr)
	if is_text && !is_call do if from := evaluate(source, state) or_return; from.kind != .Slice do return text_in(from), true
	// A pointer to something new belongs to the caller then.
	if place, is_place := pointed_at(expression, state); is_place && place.is_new && len(place.path) == 0 do return as_type(evaluate_pointer(expression, state) or_return, type, expression)
	if type.kind != .Slice do must_be_only_one(expression, {type = type}, returned_from = state) or_return
	if type.kind != .Slice && !is_text && !(is_map_type(type) && type.kind == .Record) do return evaluate_as(expression, state, type, may_write)
	if whole, is_whole := source.derived_expr.(^ast.Slice_Expr); is_whole && whole.low == nil do source = strip_parens(whole.expr) // with a[1:] nobody could delete it
	name := plain_name(source)
	_, is_literal := source.derived_expr.(^ast.Comp_Lit)
	if known := lookup(state.env[:], name); known != nil do if _, is_part := known.value.special.(^Place); is_part || known.value.kind == .Array {
		return {}, unsupported(expression.pos, "returning %s, which is a part of a variable,", quoted(expression))
	}
	if name != "nil" && !is_literal && !is_call && lookup_position(state.env[:], name) < len(verifier.theorem.params) && !(verifier.inlining == 0 && returns_a_part(verifier.theorem)) {
		return {}, unsupported(expression.pos, "returning %s, which somebody else could change, and only a slice made by make, a local one, nil or what a call returns", quoted(expression))
	}
	for later in find_all(verifier.theorem.lit.body, ^ast.Defer_Stmt) do if name != "" && deleted_by(later.stmt) == name {
		return {}, unsupported(expression.pos, "returning '%s', which is deleted by the defer on line %d,", name, line_in_file(later.pos.line))
	}
	if !is_text do return evaluate_as(expression, state, type, may_write)
	from := evaluate(source, state) or_return
	if from.kind != .Slice || from.type.element != type_of_sized(8) do return {}, unsupported(expression.pos, quoted(expression))
	return text_from(from), true
}

// return h.bytes[2:], where h is a parameter
returns_a_part :: proc(theorem: ^Theorem) -> bool {
	if theorem.lit == nil || theorem.lit.body == nil || theorem.trusted do return false
	types := make([]^Type, max(len(theorem.results), 1), context.temp_allocator)
	types[0] = theorem.result.type
	for result, i in theorem.results do types[i] = result.type
	for returned in find_all(theorem.lit.body, ^ast.Return_Stmt) do if len(returned.results) == len(types) do for result, i in returned.results {
		if types[i] == nil || types[i].kind != .Slice || types[i].is_dynamic do continue
		if _, is_call := strip_parens(result).derived_expr.(^ast.Call_Expr); is_call do continue
		for param in theorem.params do if param.name == root_name(result) do return true
	}
	return false
}

inside_of_text :: proc(expression: ^ast.Expr) -> (inside: ^ast.Expr, is_text: bool) {
	inside = strip_parens(expression)
	call := inside.derived_expr.(^ast.Call_Expr) or_return
	if plain_name(call.expr) != "string" || len(call.args) != 1 do return
	return strip_parens(call.args[0]), true
}

has_fixed_indices :: proc(target: ^ast.Expr) -> bool {
	#partial switch e in target.derived_expr {
	case ^ast.Ident: return true
	case ^ast.Paren_Expr: return has_fixed_indices(e.expr)
	case ^ast.Selector_Expr: return has_fixed_indices(e.expr)
	case ^ast.Index_Expr: return is_fixed(e.index) && has_fixed_indices(e.expr)
	}
	return false
}

is_fixed :: proc(expression: ^ast.Expr) -> bool {
	#partial switch e in expression.derived_expr {
	case ^ast.Ident, ^ast.Basic_Lit: return true
	case ^ast.Paren_Expr: return is_fixed(e.expr)
	case ^ast.Unary_Expr: return is_fixed(e.expr)
	case ^ast.Binary_Expr: return is_fixed(e.left) && is_fixed(e.right)
	case ^ast.Call_Expr:
		name, is_name := e.expr.derived_expr.(^ast.Ident)
		return is_name && name.name == "len" && len(e.args) == 1 && is_fixed(e.args[0])
	}
	return false
}

// '+' of '+='
operator_of :: proc(assignment: tokenizer.Token_Kind) -> tokenizer.Token_Kind {
	#partial switch assignment {
	case .Add_Eq:     return .Add
	case .Sub_Eq:     return .Sub
	case .Mul_Eq:     return .Mul
	case .Quo_Eq:     return .Quo
	case .Mod_Eq:     return .Mod
	case .Mod_Mod_Eq: return .Mod_Mod
	case .Cmp_And_Eq: return .Cmp_And
	case .Cmp_Or_Eq:  return .Cmp_Or
	case .And_Eq:     return .And
	case .Or_Eq:      return .Or
	case .Xor_Eq:     return .Xor
	case .And_Not_Eq: return .And_Not
	case .Shl_Eq:     return .Shl
	case .Shr_Eq:     return .Shr
	}
	return .Invalid
}

// Without it a node is a value like a number, and nobody knows who else sees a change of it.
needs_the_tag :: proc(record: ^Record, what: string, line: int) -> bool {
	tag :: "`verif:\"heap\"`"
	link := "next"
	for field in record.fields do if field.type.kind == .Pointer && field.type.record == record { link = field.name; break }
	return not_verified_as(.Unsupported, line, "%s needs the tag %s on the pointers in '%s', like in '%s: ^%s %s'", what, tag, record.name, link, record.name, tag)
}

// Where .x[i] is in something of this type
path_of_parts :: proc(parts: []^ast.Expr, type: ^^Type, path: ^[dynamic]Step, low: Term, state: ^State, whole: ^ast.Expr) -> (has_index, ok: bool) {
	for part, j in parts do #partial switch e in part.derived_expr {
	case ^ast.Index_Expr:
		if is_map_type(type^) {
			append(path, Step{is_key = true, index = key_in_code(e.index, type^, state) or_return})
			type^ = type^.record.fields[BELONGS].type.element
			if j + 1 < len(parts) do return false, unsupported(whole.pos, "a change inside of an element of a map")
			continue
		}
		_, index := evaluate_index(e, state) or_return
		append(path, Step{index = index if j > 0 || low == nil else simplified(add(low, index))})
		has_index = true
		type^ = type^.element
	case ^ast.Selector_Expr:
		if at, one := component_named(type^, e.field.name); one {
			append(path, Step{index = int_const(i64(at))})
			type^ = type^.element
			continue
		}
		if type^.kind == .Record do if owner := promoted_by(type^.record, e.field.name); owner >= 0 {
			append(path, Step{field = owner})
			type^ = type^.record.fields[owner].type
		}
		field := find_field(type^.record, e.field.name) if has_fields(type^) && !heap_pointer(type^) else -1
		// everything behind a pointer stays as it is
		if field < 0 && type^.kind == .Pointer && type^.record != nil && find_field(type^.record, e.field.name) >= 0 {
			return false, needs_the_tag(type^.record, fmt.tprintf("changing '%s' behind a '^%s'", e.field.name, type^.record.name), whole.pos.line)
		}
		if field < 0 do return false, unsupported(whole.pos, "assigning to '%s' of something other than a local struct", e.field.name)
		append(path, Step{field = field})
		type^ = type^.record.fields[field].type
	}
	return has_index, true
}

execute_assign :: proc(statement: ^ast.Assign_Stmt, state: ^State) -> (ok: bool) {
	if exchange(statement, state) || take_over(statement, state) do return true
	gets_results := len(statement.rhs) == 1 && len(statement.lhs) > 1
	if len(statement.lhs) != len(statement.rhs) && !gets_results do return unsupported(statement.pos, "an assignment with a different number of values")
	op := operator_of(statement.op.kind)
	if op == .Invalid && statement.op.kind != .Eq do return unsupported(statement.pos, "'%s'", statement.op.text)
	Target :: struct {
		binding: ^Binding,
		position: int, // of it in the environment
		path: []Step,
		has_index: bool,
		length: Term, // before the values on the right are calculated
	}
	targets := make([]Target, len(statement.lhs))
	for lhs, i in statement.lhs {
		parts: [dynamic]^ast.Expr
		expression, is_all := strip_parens(lhs), false
		column: ^Binding // of the heap
		slot: Term
		for {
			column, slot = heap_target(expression, state) or_return
			if column != nil do break
			#partial switch e in expression.derived_expr {
			case ^ast.Index_Expr: inject_at(&parts, 0, expression); expression = strip_parens(e.expr); continue
			case ^ast.Selector_Expr: inject_at(&parts, 0, expression); expression = strip_parens(e.expr); continue
			case ^ast.Deref_Expr: if plain_name(e.expr) != "" do expression, is_all = strip_parens(e.expr), true
			}
			break
		}
		if column != nil {
			type, path := column.value.type.element, make([dynamic]Step)
			append(&path, Step{index = slot})
			path_of_parts(parts[:], &type, &path, nil, state, lhs) or_return
			targets[i] = {binding = column, position = -1, path = path[:], has_index = true}
			continue
		}
		name := name_of_identifier(expression) or_return
		if name == "_" && op == .Invalid && len(parts) == 0 do continue
		position := lookup_position(state.env[:], name)
		if position < 0 do return unsupported(lhs.pos, "assigning to '%s', which isn't a local variable,", name)
		type := state.env[position].value.type
		is_behind := is_variable_of_caller(name, state) && (len(parts) > 0 || is_all || is_package_variable(name))
		if position < len(verifier.theorem.params) && verifier.theorem.only_elements[name] && len(parts) > 1 do is_behind = true
		path: [dynamic]Step
		low: Term
		if known, is_other := state.env[position].value.special.(^Place); is_other && (known.is_name || len(parts) > 0 || is_all) {
			if known.variable < 0 do return unsupported(lhs.pos, ABOUT_GONE, name)
			append(&path, ..known.path)
			position, low = known.variable, known.low
			type = value_of_target(state.env[position].value, known.path).type
			is_behind = state.env[position].is_of_caller || state.env[position].value.kind == .Slice || verifier.theorem.only_elements[state.env[position].name]
		} else if is_all && !is_behind do return unsupported(lhs.pos, "a change of what is behind '%s', which other pointers can see too,", name)
		if is_behind do must_not_be_nil(state, name, lhs.pos.line)
		if position < len(verifier.theorem.params) && !is_behind && (len(parts) == 0 || type.kind != .Slice) do return unsupported(lhs.pos, "assigning to a parameter")
		if state.env[position].ghost_type != nil do return unsupported(lhs.pos, "assigning to the ghost variable '%s' in the code", name)
		targets[i].has_index = path_of_parts(parts[:], &type, &path, low, state, lhs) or_return
		targets[i].binding, targets[i].position, targets[i].path, targets[i].length = &state.env[position], position, path[:], state.env[position].value.len
	}
	values := make([]Value, len(statement.lhs))
	if gets_results do values = evaluate_results(statement.rhs[0], state, len(statement.lhs)) or_return
	else do for rhs, i in statement.rhs {
		if op == .Cmp_And || op == .Cmp_Or { // what is on the right isn't even calculated if the left side says it all
			current := value_of_target(targets[i].binding.value, targets[i].path)
			values[i] = evaluate_guarded(rhs, state, current.ast if op == .Cmp_And else not(current.ast)) or_return
			continue
		}
		if op == .Invalid && targets[i].binding != nil && len(targets[i].path) == 0 && (targets[i].binding.value.kind == .Pointer || targets[i].binding.value.kind == .Slice) {
			names := len(state.env)
			other, is_other := another_name(targets[i].binding.name, rhs, state) or_return
			if is_other {
				values[i] = other
				if known, is_place := other.special.(^Place); is_place && known.variable >= targets[i].position do return unsupported(rhs.pos, "'%s' for something that is declared after it" if len(state.env) == names else "'%s' for something new that is changed later, unless it is declared with it,", targets[i].binding.name)
				continue
			}
		}
		// A call that changes a slice would need to know if it comes before the index of the target, if that has an element of a slice in it.
		values[i] = evaluate_outer(rhs, state, len(statement.rhs) == 1 && (!targets[0].has_index || op == .Invalid && has_fixed_indices(statement.lhs[0]))) or_return
		_, is_call := strip_parens(rhs).derived_expr.(^ast.Call_Expr)
		must_be_only_one(rhs, values[i]) or_return
		_, is_literal := strip_parens(rhs).derived_expr.(^ast.Comp_Lit)
		if targets[i].binding != nil && len(targets[i].path) > 0 do may_be_kept(state, values[i], rhs, has_index(targets[i].path)) or_return
		else if values[i].kind == .Slice && (!is_call && !is_literal || targets[i].binding == nil) do return unsupported(rhs.pos, "assigning a slice that isn't a new one from make or from a call")
	}
	for target, i in targets do if target.has_index && target.binding.value.len != target.length {
		call, _ := without_exit(statement.rhs[min(i, len(statement.rhs) - 1)]).derived_expr.(^ast.Call_Expr)
		if call == nil || built_in_called(call) != "pop" do return unsupported(statement.pos, "writing to %s, when the call on the right side may move '%s' to other memory first,", quoted(statement.lhs[i]), target.binding.name)
	}
	// a[i], a[j] = a[j], a[i] is what a lemma about is_swapped is for.
	is_swap := len(targets) == 2 && len(statement.rhs) == 2 && op == .Invalid && !verifier.is_small && targets[0].binding != nil && targets[0].binding == targets[1].binding && len(targets[0].path) == 1 && len(targets[1].path) == 1
	is_swap = is_swap && targets[0].binding.value.kind == .Slice && code_of(statement.lhs[0]) == code_of(statement.rhs[1]) && code_of(statement.lhs[1]) == code_of(statement.rhs[0]) && is_used_in_a_lemma("is_swapped")
	before: Value
	if is_swap do before = targets[0].binding.value
	for target, i in targets {
		if target.binding == nil do continue
		current := value_of_target(target.binding.value, target.path)
		value := values[i]
		if op != .Invalid {
			must_be_divisible(state, op, current, value, statement.pos.line)
			verifier.calculating = {node = statement, line = statement.pos.line}
			value, ok = binary(op, current, value)
			if !ok do return unsupported(statement.pos, "'%s' on these types", statement.op.text)
			if len(verifier.roundings) > 0 do keep_roundings(state.path, statement.pos.line)
		}
		value, ok = coerce(value, current.type)
		if !ok do return unsupported(statement.pos, "assigning a value of another type")
		if target.binding.ghost_type != nil && current.type == type_bool do count_heap_write(state, target.binding.name, current.ast, value.ast)
		if target.position >= 0 do elements_change(state, target.binding.value, {variable = target.position, path = target.path}, statement.pos) or_return
		changed := with_change(target.binding.value, target.path, value)
		if len(target.path) > 0 && target.path[0].index != nil && !target.path[0].is_key && target.binding.ghost_type == nil && verifier.defining == nil {
			// With a name, so that Z3 doesn't merge it with the next stores: the facts about is_permutation need every step.
			named := fresh_constant(target.binding.name, sort_of(changed.type))
			assume(state, equal(named, changed.ast))
			if has_inner_slices(changed.type) {
				table := changed
				table.ast = named
				note_newest(state, table)
				verifier.memories.tables[named] = changed.ast
				verifier.memories.ours[named] = are_ours(state.path, target.binding.value) && are_ours(state.path, value)
			}
			// Z3 looks at an element of the old slice for one of the new slice, but not the other way round.
			k := fresh_constant("k", int_sort)
			old := element_at(target.binding.value.ast, k)
			if allowed_in_pattern(old) do assume(state, for_all({k}, {pattern(old)}, or(equal(k, target.path[0].index), equal(element_at(named, k), old))))
			changed.ast = named
		}
		must_be_allowed(state, {column = target.binding.name if target.position < 0 else "", variable = target.position, path = target.path}, statement.pos.line)
		if target.position < 0 {
			name, address := target.binding.name, target.path[0].index
			older := slice.clone(state.env[:]) if !strings.has_suffix(name, "#cells") && is_new_address(address) else nil
			target.binding.value = changed
			for record in verifier.records_in_order do if older != nil && len(record.heap_fields) > 0 && strings.has_prefix(name, heap_column(record, "")) {
				assume(state, older_nodes_keep_their_sets(older, state.env[:], record, address, is_certain = false))
			}
		} else {
			change_variable(state, target.position, changed)
			if has_inside(current.type, {.Slice}) do forget_places_in(state, target.position, target.path)
		}
	}
	if is_swap {
		swapped := apply(facts_about(before.type.element).is_swapped, before.ast, targets[0].binding.value.ast, int_const(0), targets[0].path[0].index, targets[1].path[0].index, before.len)
		append(&verifier.applied, swapped)
		assume(state, swapped)
	}
	return true
}

is_used_in_a_lemma :: proc(name: string) -> bool {
	for lemma in verifier.lemmas do if lemma.body != nil do for node in nodes_in(lemma.body) do if node.type == .Func && node.text == name do return true
	return false
}

Step :: struct {
	field: int,
	index: Term,
	is_key: bool,
}

value_of_target :: proc(value: Value, path: []Step) -> Value {
	value := value
	for step in path do value = after_step(value, step)
	return value
}

after_step :: proc(value: Value, step: Step) -> Value {
	if step.index == nil do return get_field(value, step.field)
	if step.is_key do return element_of_map(value, step.index)
	return element_of(value, step.index)
}

with_change :: proc(value: Value, path: []Step, new_value: Value) -> Value {
	if len(path) == 0 do return new_value
	value := value
	part := with_change(after_step(value, path[0]), path[1:], new_value)
	if path[0].is_key do return with_key(value, path[0].index, part)
	if path[0].index != nil {
		value.ast = with_element(value.ast, path[0].index, part.ast if part.kind != .Slice else stored(value.type.element, part))
		add_once(&verifier.indices, path[0].index) // what an exists looks for is often what was written
		return value
	}
	return with_field(value, path[0].field, part)
}

// The variables of a block are gone after it. What was deferred in there is done now, the last one first, with the variables that it knew.
leave_scope :: proc(states: [dynamic]State, depth: int) -> (out: [dynamic]State, ok: bool) {
	is_deferred :: proc(state: State, depth: int) -> int { #reverse for binding, i in state.env do if i >= depth && binding.later != nil do return i; return -1 }
	some_have := false
	for &state in states {
		some_have ||= is_deferred(state, depth) >= 0
		if !some_have do resize(&state.env, depth)
	}
	if !some_have do return states, true
	for &state in states {
		at := is_deferred(state, depth)
		if at < 0 {
			resize(&state.env, depth)
			append(&out, state)
			continue
		}
		later := state.env[at].later
		resize(&state.env, at)
		one: [dynamic]State
		append(&one, state)
		one = execute_statement(later, one) or_return
		one = leave_scope(one, depth) or_return
		append(&out, ..one[:])
	}
	return out, true
}

lookup :: proc(env: []Binding, name: string) -> ^Binding { position := lookup_position(env, name); return nil if position < 0 else &env[position] }

lookup_position :: proc(env: []Binding, name: string) -> int {
	#reverse for binding, i in env do if binding.name == name do return i
	return -1
}


fork :: proc(state: ^State, condition: Term) -> (other: State) {
	other = state^
	other.path, other.env, other.labels = and(state.path, condition), slice.clone_to_dynamic(state.env[:]), slice.clone_to_dynamic(state.labels[:])
	return
}

// An element write cannot change another slice's length. Permit len(x)
// and calls known to use only len(x). An alias, a content read anywhere
// in the body or a content-dependent contract still needs separation.
only_uses_length :: proc(theorem: ^Theorem, name: string, depth := 0) -> bool {
	allowed: map[^ast.Ident]bool
	for call in find_all(theorem.lit.body, ^ast.Call_Expr) {
		for arg, i in call.args {
			id, ok := strip_parens(arg).derived_expr.(^ast.Ident)
			if !ok || id.name != name do continue
			target := plain_name(call.expr)
			if target == "" || is_declared_in(theorem, target) do continue
			if len(call.args) == 1 && built_in_called(call) == "len" {
				allowed[id] = true
				continue
			}
			// A direct read-only wrapper around len preserves the same
			// property. Unknown or recursive calls stay conservative.
			callee := find_procedure(target)
			if callee == nil do callee = find_helper(target)
			if depth >= 3 || callee == nil || callee == theorem || !callee.supported || callee.trusted || callee.lit.body == nil || len(callee.params) != len(call.args) do continue
			param := callee.params[i]
			if param.type.kind == .Slice && !callee.changed[param.name] && only_uses_length(callee, param.name, depth+1) do allowed[id] = true
		}
	}
	for id in find_all(theorem.lit.body, ^ast.Ident) do if id.name == name && !allowed[id] do return false
	observes :: proc(node: ^Ast_Node, name: string) -> bool {
		if node == nil do return false
		if node.type == .Ident && node.text == name do return true
		if node.type == .Func && node.text == "len" && len(node.children) == 1 && first(node).type == .Ident do return false
		for child in node.children do if observes(child, name) do return true
		return false
	}
	for clause in clauses_of(theorem) do if observes(clause.prop, name) do return false
	return true
}

needs_separation :: proc(theorem: ^Theorem, a, b: string) -> bool {
	if theorem.resized[a] || theorem.resized[b] do return true
	return theorem.changed[a] && !theorem.length_only[b] || theorem.changed[b] && !theorem.length_only[a]
}
