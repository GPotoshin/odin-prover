package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"

/*
VARIABLES OF A PACKAGE

	emitter: Emitter
	// @Verif modifies emitter.pc
	// @Verif ensures emitter.pc == old(emitter.pc) + 1
	byte_out :: proc() { emitter.pc += 1 }

A procedure that uses one, or calls one that does, gets another parameter for it behind its own ones, and passes it on. So it is like a variable
of the caller, as with emitter: ^Emitter, and there are no other rules for it: what a call changes, 'modifies', old() and the order of the calls
are the ones of places.odin. At the beginning it can have any value, because nobody knows what ran before.

In the text its name has a letter behind it that no code has. So a local variable with the same name is another one.

One that is a pointer is like a parameter of that type, as long as nobody here gives it another value or changes what could be behind it.

One that no code ever changes has its first value, like a table with @(rodata). That can be a slice too, if it is only used like a[i], len(a) and
in loops, so that nobody else gets its memory. Others can import the package and change it, unless it is private
or the program itself, so the result says 'if nobody changes' it.
*/

PACKAGE_VARIABLE :: "\u02b9"

Package_Variable :: struct {
	name: string,
	declaration: ^ast.Value_Decl,
	at: int,
	is_changed, is_private: bool,
}

is_package_variable :: proc(name: string) -> bool { return strings.has_suffix(name, PACKAGE_VARIABLE) }

without_marks :: proc(text: string) -> string {
	if !strings.contains(text, PACKAGE_VARIABLE) do return text
	clean, _ := strings.replace_all(text, PACKAGE_VARIABLE, "")
	return clean
}

// The spans say where the parts of the text are that come from the code, and they move to the front.
without_marks_in :: proc(text: string, spans: []Span) -> string {
	if !strings.contains(text, PACKAGE_VARIABLE) do return text
	// write_with_edits emits spans in order. Count each marker once.
	previous, removed := 0, 0
	for &span in spans {
		removed += strings.count(text[previous:span.at], PACKAGE_VARIABLE) * len(PACKAGE_VARIABLE)
		previous = span.at
		span.at -= removed
	}
	return without_marks(text)
}

// counter: int, but not a procedure, and not what nobody can change
can_be_changed :: proc(declaration: ^ast.Value_Decl) -> bool {
	if !declaration.is_mutable || strings.contains(verifier.file.src, PACKAGE_VARIABLE) do return false
	for value in declaration.values do if is_procedure(value) do return false
	for attribute in declaration.attributes do for entry in attribute.elems do if plain_name(entry) == "rodata" do return false
	return true
}

find_package_variables :: proc() {
	for declaration in value_decls() do for name, i in declaration.names do if is_package_variable(plain_name(name)) {
		source := source_of(declaration.pos.line)
		is_private := source.owner.name == "main" || source.file != nil && visibility(source.file.tree, declaration) != .Public
		verifier.variables[plain_name(name)] = new_clone(Package_Variable{name = plain_name(name), declaration = declaration, at = i, is_private = is_private})
	}
}

// Everything that could change one is counted, also if it can't be reached.
find_changed_variables :: proc(all: []^Theorem) {
	change :: proc(expression: ^ast.Expr) { if variable := verifier.variables[root_name(expression)]; variable != nil do variable.is_changed = true }
	for theorem in all do for node in nodes_in(theorem.lit) do #partial switch n in node.derived {
	case ^ast.Assign_Stmt: for target in n.lhs do change(target)
	case ^ast.Unary_Expr:  if n.op.kind == .And do change(n.expr)
	case ^ast.Slice_Expr:  change(n.expr)
	case ^ast.Using_Stmt:  for used in n.list do change(used)
	case ^ast.Range_Stmt:  for value in n.vals do if value != nil do if address, is_address := value.derived_expr.(^ast.Unary_Expr); is_address && address.op.kind == .And do change(n.expr)
	case ^ast.Call_Expr:   if changes_the_first(built_in_called(n)) && len(n.args) > 0 do change(n.args[0])
	}
	leaks: map[string]bool
	for theorem in all {
		is_read: map[^ast.Expr]bool
		for node in nodes_in(theorem.lit) do #partial switch n in node.derived {
		case ^ast.Index_Expr: is_read[strip_parens(n.expr)] = true
		case ^ast.Range_Stmt: is_read[strip_parens(n.expr)] = true
		case ^ast.Call_Expr:  if plain_name(n.expr) == "len" && len(n.args) == 1 do is_read[strip_parens(n.args[0])] = true
		}
		for ident in find_all(theorem.lit, ^ast.Ident) do if is_package_variable(ident.name) && !is_read[ident] do leaks[ident.name] = true
	}
	for name, variable in verifier.variables {
		be_quiet()
		type := type_of_variable(variable)
		if type != nil && type.kind == .Slice && !type.is_dynamic && !leaks[name] do type = type.element
		// Who has a copy of a slice can write to it too.
		if type == nil || has_inside(type, {.Slice, .Pointer, .Procedure, .Union, .Unknown, .Map}) do variable.is_changed = true
		value := first_value(variable)
		if value == nil do variable.is_changed = true
		else do for node in nodes_in(value) do #partial switch n in node.derived { // it isn't calculated here, because Z3 starts again later
		case ^ast.Call_Expr: variable.is_changed = true
		case ^ast.Ident:     if is_package_variable(n.name) do variable.is_changed = true
		}
	}
}

first_value :: proc(variable: ^Package_Variable) -> ^ast.Expr {
	declaration := variable.declaration
	return declaration.values[0] if declaration.type == nil && len(declaration.names) == 1 && len(declaration.values) == 1 else nil
}

type_of_variable :: proc(variable: ^Package_Variable) -> ^Type {
	be_quiet()
	declaration := variable.declaration
	type := declaration.type
	if type == nil && len(declaration.values) == len(declaration.names) {
		literal, is_literal := strip_parens(declaration.values[variable.at]).derived_expr.(^ast.Comp_Lit)
		if !is_literal do return inferred_default(declaration.values[variable.at]).type
		if type = literal.type; type == nil do return nil
		if array, is_array := type.derived_expr.(^ast.Array_Type); is_array && array.len != nil && counts_elements(array.len) {
			length, is_known := global_array_length(plain_name(declaration.names[variable.at]))
			element := read_element(array.elem, type.pos) or_else nil
			return unique_type({kind = .Array, element = element, length = int(length)}) if is_known && element != nil else nil
		}
	}
	if type == nil do return nil
	return read_type(type, type.pos) or_else nil
}

// Which ones does each procedure need? Every call gives them to the callee, behind what it gives already.
pass_package_variables :: proc(all: []^Theorem) {
	defer verifier.calls_are_complete = true
	find_package_variables()
	if len(verifier.variables) == 0 do return
	find_changed_variables(all)
	for changed := true; changed; {
		changed = false
		for pred in verifier.preds do if !pred.has_variables do for node in nodes_in(pred.body) {
			pred.has_variables ||= node.type == .Ident && is_package_variable(node.text)
			for used in node.meanings do pred.has_variables ||= used.has_variables
			changed ||= pred.has_variables
		}
	}
	variables: [dynamic]^Package_Variable
	for declaration in value_decls() do for name in declaration.names do if variable := verifier.variables[plain_name(name)]; variable != nil && variable.declaration == declaration do append(&variables, variable)
	by_name: map[string]^Theorem
	for theorem in all do if theorem.key not_in by_name do by_name[theorem.key] = theorem
	called := make(map[^Theorem]map[^Theorem]bool)
	uses := make(map[^Theorem][]bool)
	note :: proc(theorem: ^Theorem, uses: []bool, variables: []^Package_Variable, name: string) {
		if !is_package_variable(name) do return
		at, is_one := slice.linear_search(variables, verifier.variables[name])
		if !is_one do return
		if variables[at].is_changed do uses[at] = true
		else if !variables[at].is_private do add_once(&theorem.tables, name_in_file(without_marks(name)))
	}
	for theorem in all {
		its := make([]bool, len(variables))
		uses[theorem] = its
		lengths: map[^ast.Expr]bool // len(table) is known from its type
		for call in find_all(theorem.lit, ^ast.Call_Expr) {
			if plain_name(call.expr) == "len" && len(call.args) == 1 do if _, is_known := global_array_length(plain_name(call.args[0])); is_known do lengths[strip_parens(call.args[0])] = true
			for callee in called_by(call, by_name) {
				if theorem not_in called do called[theorem] = {}
				(&called[theorem])[callee] = true
			}
		}
		for ident in find_all(theorem.lit, ^ast.Ident) do if !lengths[ident] do note(theorem, its, variables[:], ident.name)
		for clause in clauses_of(theorem) do for node in nodes_in(clause.prop) {
			if node.type == .Ident do note(theorem, its, variables[:], node.text)
			used: [dynamic]^Pred
			for pred in node.meanings do add_once(&used, pred)
			for i := 0; i < len(used); i += 1 do for part in nodes_in(used[i].body) {
				if part.type == .Ident do note(theorem, its, variables[:], part.text)
				for pred in part.meanings do add_once(&used, pred)
			}
		}
		for used, i in its do if used do append(&theorem.own_variables, variables[i].name)
	}
	// All procedures of a group get the same ones, because the values decide which one is called.
	for value in all_values() do if group, is_group := value.derived_expr.(^ast.Proc_Group); is_group {
		for a in group.args do for b in group.args do if one, other := by_name[plain_name(a)], by_name[plain_name(b)]; one != nil && other != nil && one != other {
			if one not_in called do called[one] = {}
			(&called[one])[other] = true
		}
	}
	for changed := true; changed; {
		changed = false
		for theorem in all do for callee in called[theorem] do for used, i in uses[callee] do if used && !uses[theorem][i] do uses[theorem][i], changed = true, true
	}
	for theorem in all do for used, i in uses[theorem] do if used do append(&theorem.variables, variables[i].name)
	seen: map[^ast.Call_Expr]bool
	for theorem in all do for call in find_all(theorem.lit, ^ast.Call_Expr) do if !seen[call] {
		seen[call] = true
		callees := called_by(call, by_name)
		if len(callees) == 0 || len(callees[0].variables) == 0 || len(call.args) != number_of_own_params(callees[0]) do continue
		args := slice.clone_to_dynamic(call.args)
		for name in callees[0].variables do append(&args, identifier(call, name))
		call.args = args[:]
	}
}

all_values :: proc() -> []^ast.Expr {
	values := make([dynamic]^ast.Expr, context.temp_allocator)
	for declaration in value_decls() do append(&values, ..declaration.values)
	return values[:]
}

// All members of a group, because the values decide which one it is
called_by :: proc(call: ^ast.Call_Expr, by_name: map[string]^Theorem) -> []^Theorem {
	named :: proc(name: string, by_name: map[string]^Theorem) -> ^Theorem { return by_name[name] if by_name != nil else find_any_procedure(name) }
	found := make([dynamic]^Theorem, context.temp_allocator)
	name := plain_name(call.expr)
	if theorem := named(name, by_name); theorem != nil do append(&found, theorem)
	else if value := find_declaration(name); value != nil do if group, is_group := value.derived_expr.(^ast.Proc_Group); is_group {
		for member in group.args {
			expression := member
			if condition, has_condition := member.derived_expr.(^ast.Binary_Expr); has_condition do expression = condition.left
			if theorem := named(plain_name(expression), by_name); theorem != nil do append(&found, theorem)
		}
	}
	return found[:]
}

number_of_own_params :: proc(theorem: ^Theorem) -> (count: int) {
	if theorem.lit.type.params != nil do for field in theorem.lit.type.params.list do count += max(len(field.names), 1)
	return
}

// They are behind the parameters that the code has. A pointer could lead to what somebody else has too, so nothing could be said about that.
add_package_variables :: proc(theorem: ^Theorem, params: ^[dynamic]Param) -> (ok: bool) {
	for name in theorem.variables {
		variable := verifier.variables[name]
		type := type_of_variable(variable)
		is_used := slice.contains(theorem.own_variables[:], name) && !theorem.trusted
		why := ""
		switch {
		case type == nil:                                    why = "has a type that isn't supported"
		case type.kind == .Procedure:                        why = "is a procedure, and it could be any"
		case type.kind == .Pointer:                          why = why_not_behind(theorem, variable, type, params[:])
		case type.kind == .Slice && !type.is_dynamic:        why = "is a slice, so somebody else can write to it"
		case has_type_invariant(type):                       why = "has a type with invariants, and nobody knows if they are true at the beginning"
		}
		if why != "" {
			if is_used do return not_verified_as(.Unsupported, line_of(theorem), "the package variable '%s' %s", name_in_file(name), why)
			type = opaque_type(name)
		}
		if type.kind != .Slice && type.kind != .Pointer && is_written_variable(theorem, name) do theorem.changed[name] = true
		append(params, Param{name, type})
	}
	return true
}

// It can be nil, and what is behind it can be a variable that this procedure gets in another way too.
why_not_behind :: proc(theorem: ^Theorem, variable: ^Package_Variable, type: ^Type, params: []Param) -> string {
	if heap_pointer(type) do return "is a pointer into a heap"
	if theorem.trusted || writes_through(theorem.lit, variable.name) do return "is a pointer, and it or what is behind it is changed here"
	could_be_the_same :: proc(type, behind: ^Type) -> bool {
		if type == nil do return false
		other := type_behind(type) if type.kind == .Pointer else type
		return other == behind || other.record != nil && leads_to(behind, other.record) || behind.record != nil && leads_to(other, behind.record)
	}
	behind := type_behind(type)
	for param in params do if theorem.changed[param.name] && could_be_the_same(param.type, behind) do return fmt.tprintf("is a pointer, and '%s', which is changed here, could be behind it", name_in_file(param.name))
	for name in theorem.variables do if name != variable.name && writes_through(theorem.lit, name) && could_be_the_same(type_of_variable(verifier.variables[name]), behind) {
		return fmt.tprintf("is a pointer, and '%s', which is changed here, could be behind it", name_in_file(name))
	}
	return ""
}

is_written_variable :: proc(theorem: ^Theorem, name: string) -> bool {
	return writes_through(theorem.lit, name) || theorem.trusted && slice.contains(theorem.own_variables[:], name) && verifier.variables[name].is_changed
}

// Is this name a local variable, a parameter or a result where it is used?
is_local_at :: proc(code: ^ast.Node, used: ^ast.Ident) -> bool {
	Scope_Search :: struct {
		used: ^ast.Ident,
		is_found: bool,
		ends: [dynamic]int, // of the scopes around this place
		closed: map[^ast.Node]bool,
	}
	is_inside :: proc(used: ^ast.Ident, node: ^ast.Node) -> bool { return used.pos.offset >= node.pos.offset && used.pos.offset < node.end.offset }
	visit :: proc(search: ^Scope_Search, node: ^ast.Node, end: int) {
		Child :: struct { search: ^Scope_Search, end: int, outer: ^ast.Node }
		if node == nil || search.is_found do return
		end := end
		names :: proc(search: ^Scope_Search, names: []^ast.Expr, is_known := true) {
			for name in names do if name != nil {
				ident, _ := without_address(name).derived_expr.(^ast.Ident)
				if ident != nil && (ident == search.used || is_known && ident.name == search.used.name) do search.is_found = true
			}
		}
		#partial switch n in node.derived {
		case ^ast.Proc_Lit:
			if !is_inside(search.used, n) do return
			for list in ([2]^ast.Field_List{n.type.params, n.type.results}) do if list != nil do for field in list.list do names(search, field.names)
			visit(search, n.body, n.end.offset)
			return
		case ^ast.Proc_Type: return
		case ^ast.When_Stmt: // what is declared in there is also known behind it
			for part in ([2]^ast.Stmt{n.body, n.else_stmt}) do if part != nil {
				if block, is_block := part.derived_stmt.(^ast.Block_Stmt); is_block do for statement in block.stmts do visit(search, statement, end)
				else do visit(search, part, end)
			}
			return
		case ^ast.Block_Stmt, ^ast.If_Stmt, ^ast.For_Stmt, ^ast.Switch_Stmt, ^ast.Case_Clause:
			if !is_inside(search.used, node) do return
			end = node.end.offset
		case ^ast.Range_Stmt:
			if !is_inside(search.used, n) do return
			names(search, n.vals, is_inside(search.used, n.body))
			end = n.end.offset
		case ^ast.Type_Switch_Stmt:
			if !is_inside(search.used, n) do return
			if tag, is_assignment := n.tag.derived_stmt.(^ast.Assign_Stmt); is_assignment do names(search, tag.lhs, is_inside(search.used, n.body))
			end = n.end.offset
		case ^ast.Value_Decl:
			names(search, n.names, search.used.pos.offset < end && (!n.is_mutable || search.used.pos.offset >= n.end.offset))
		}
		child := Child{search, end, node}
		ast.walk(&ast.Visitor{data = &child, visit = proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			child := cast(^Child)visitor.data
			if node == nil do return nil
			if node == child.outer do return visitor
			visit(child.search, node, child.end)
			return nil
		}}, node)
	}
	search := Scope_Search{used = used}
	visit(&search, code, code.end.offset)
	return search.is_found
}

without_address :: proc(expression: ^ast.Expr) -> ^ast.Expr {
	if address, is_address := expression.derived_expr.(^ast.Unary_Expr); is_address && address.op.kind == .And do return address.expr
	return expression
}
