package main

import "core:fmt"
import "core:odin/ast"
import "core:path/filepath"
import "core:slice"
import "core:strings"

/*
Writes a clause as Odin code, so that a build can try it: see runs.odin. A 'forall k in 0..<n' becomes a loop, a pred a procedure, and what isn't
exact in Odin (Zahl) is calculated with i128, where an overflow makes the run useless instead of wrong.
*/

// A name of another package has an import of its own in front of it. See own_imports().
odin_name :: proc(name: string) -> string {
	at := strings.index_byte(name, '.')
	if at < 0 do return without_file(name)
	return fmt.aprintf("%s%s", name_of_own_import(name[:at+1]), without_file(name[at:]))
}
// model.g of another package is ff_old_model_g
name_of_old :: proc(name: string) -> string {
	whole, _ := strings.replace_all(odin_name(name), ".", "_")
	return fmt.aprintf("ff_old_%s", whole)
}

name_of_own_import :: proc(prefix: string) -> string {
	name, _ := strings.replace_all(prefix[:len(prefix)-1], "~", "_")
	return fmt.aprintf("ff_%s", name)
}

// The imports that the names in a text need, on one line: import ff_utf8 "core:unicode/utf8"; ...
own_imports :: proc(here: ^Package, text: string) -> string {
	paths: map[string]string
	for prefix, path in libraries do paths[prefix] = path
	for _, pkg in known_packages {
		if pkg.is_collection do paths[pkg.prefix], _ = strings.replace(pkg.directory[len(collections_root):], "/", ":", 1)
		else do paths[pkg.prefix], _ = filepath.rel(here.directory, pkg.directory)
	}
	lines: [dynamic]string
	for prefix, path in paths do if prefix != "" && path != "" && strings.contains(text, fmt.tprintf("%s.", name_of_own_import(prefix))) {
		append(&lines, fmt.aprintf("; import %s %q", name_of_own_import(prefix), path))
	}
	slice.sort(lines[:])
	return strings.concatenate(lines[:])
}
unique_name :: proc(g: ^Generator, what: string) -> string { g.unique += 1; return fmt.aprintf("ff_%s_%d", what, g.unique) }
say :: proc(g: ^Generator, text: string, args: ..any) { fmt.sbprintf(g.b, text, ..args); strings.write_byte(g.b, '\n') }

find_code_name :: proc(g: ^Generator, name: string) -> ^Code_Name {
	#reverse for &known in g.env do if known.name == name do return &known
	return nil
}

is_exact_node :: proc(g: ^Generator, node: ^Ast_Node) -> bool {
	#partial switch node.id {
	case .Plus, .Minus, .Times, .Divide, .Modulo, .Mod_Floor, .Bit_And, .Bit_Or, .Bit_Xor, .Bit_And_Not: return is_exact_node(g, first(node)) || is_exact_node(g, last(node))
	case .Neg, .Shift_Left, .Shift_Right: return is_exact_node(g, first(node))
	case .None:
	case: return false
	}
	#partial switch node.type {
	case .Ident:
		known := find_code_name(g, node.text)
		return known != nil && known.is_exact
	case .If: return is_exact_node(g, node.children[1]) || is_exact_node(g, last(node))
	case .Let, .Switch:
		// The names in there aren't known yet, but what they are is seldom what makes the difference.
		return is_exact_node(g, last(node)) if node.type == .Let else is_exact_node(g, last(last(node)))
	case .Func:
		switch node.text {
		case "Zahl", "Nat", "count_equal": return true
		case "old", "at", "abs": return len(node.children) > 0 && is_exact_node(g, first(node))
		case "min", "max", "clamp": for child in node.children do if is_exact_node(g, child) do return true
		}
		return len(node.meanings) > 0 && is_exact_type(node.meanings[0].result)
	}
	return false
}

is_truth :: proc(g: ^Generator, node: ^Ast_Node) -> bool {
	#partial switch node.id {
	case .Implies, .Or, .And, .Eq, .Neq, .Geq, .Gtr, .Leq, .Less, .In, .Not_In, .Not: return true
	case .None:
	case: return false
	}
	#partial switch node.type {
	case .Forall, .Exists: return true
	case .Ident: return node.text == "true" || node.text == "false"
	case .Let: return is_truth(g, last(node))
	case .If: return is_truth(g, node.children[1]) || is_truth(g, last(node))
	case .Switch: return is_truth(g, last(last(node)))
	case .Func: return len(node.meanings) > 0 && node.meanings[0].result.name == "bool"
	}
	return false
}

// Leave untyped masks such as (1 << bits) - 1 in the context of their
// operand. Passing them to a polymorphic helper first defaults them to int.
contextual_word :: proc(node: ^Ast_Node) -> bool {
	#partial switch node.id {
	case .Shift_Left, .Shift_Right: return contextual_word(first(node))
	case .Plus, .Minus, .Times, .Bit_And, .Bit_Or, .Bit_Xor, .Bit_And_Not: return contextual_word(first(node)) && contextual_word(last(node))
	}
	return node.type == .Int
}

is_loose_node :: proc(node: ^Ast_Node) -> bool { return node.type == .Member || contextual_word(node) || node.type == .Float || node.type == .Rune || node.type == .Literal && !has_node(node, .Rest) || node.type == .Ident && node.text == "nil" || node.id == .Neg && (first(node).type == .Int || first(node).type == .Float) }

// What has to run before it is in the builder then, and the text is an expression without any effects.
code_of_node :: proc(g: ^Generator, node: ^Ast_Node, exactly := false, wanted := "") -> (text: string, ok: bool) {
	if node.id != .None do return code_of_operator(g, node, exactly)
	is_exact := is_exact_node(g, node)
	number :: proc(text: string, exactly, is_exact: bool) -> (string, bool) { return fmt.aprintf("i128(%s)", text) if exactly && !is_exact else text, true }
	#partial switch node.type {
	case .Int, .Rune: return number(node.text, exactly, false)
	case .Float: return node.text, !exactly || cant_run(g, ABOUT_REALS)
	case .String:
		add_once(&g.texts, node.text)
		return node.text, true
	case .Member: return fmt.aprintf(".%s", node.text), true
	case .Literal:
		if node.type_name.name != "" {
			parts := make([]string, len(node.children))
			element := element_type_name(node.type_name)
			for child, i in node.children {
				if child.type == .Set do parts[i] = fmt.aprintf("%s = %s", code_of_node(g, first(child)) or_return, code_as(g, last(child), element) or_return)
				else do parts[i] = code_as(g, child, element) or_return
			}
			return fmt.aprintf("%s{{%s}}", code_of_type_name(node.type_name, nil), strings.join(parts, ", ")), true
		}
		if !slice.any_of_proc(node.children[:], proc(child: ^Ast_Node) -> bool { return child.type == .Rest }) {
			// In Odin it would lie on the stack, and it can be a part of the result.
			is_slice := strings.has_prefix(wanted, "[]")
			elements := list_of_code(g, node.children[:], wanted[2:] if is_slice else "", {name = wanted[len("[]FF_"):]} if wanted == "[]FF_Real" || wanted == "[]FF_Complex" else {}) or_return
			return fmt.aprintf("ff_lasting(%s{{%s}})" if is_slice && len(elements) > 0 else "%s{{%s}}", wanted if is_slice && len(elements) > 0 else "", elements), true
		}
		#reverse for child in node.children {
			if child.type == .Rest {
				rest := code_of_node(g, first(child)) or_return
				if text == "" do text = rest
				else do text = fmt.aprintf("ff_joined(%s, %s)", rest, text)
				continue
			}
			if text == "" do for other in node.children do if other.type == .Rest do text = fmt.aprintf("ff_nothing_of(%s)", code_of_node(g, first(other)) or_return)
			text = fmt.aprintf("ff_with_first(%s, %s)", code_of_node(g, child) or_return, text)
		}
		return text, true
	case .Ident:
		if known := find_code_name(g, node.text); known != nil do return number(known.code, exactly, known.is_exact)
		if len(node.meanings) == 1 do return name_of_pred(g, node.meanings[0])
		return number(odin_name(node.text), exactly, false)
	case .Forall, .Exists: return code_of_quantifier(g, node)
	case .Function: return "", cant_run(g, "a func without a name")
	case .Let:
		name := unique_name(g, node.text)
		is_exact_value := is_exact_node(g, first(node))
		say(g, "%s := %s", name, code_of_node(g, first(node)) or_return)
		append(&g.env, Code_Name{name = node.text, code = name, is_exact = is_exact_value, type = type_in_clause(g, first(node))})
		text, ok = code_of_node(g, last(node), exactly, wanted)
		pop(&g.env)
		return
	case .If, .Switch:
		type := "bool" if is_truth(g, node) else "i128" if exactly || is_exact else ""
		if node.type == .If {
			condition := code_of_node(g, first(node)) or_return
			branches: [2]string
			outer := g.b
			inside: strings.Builder
			g.b = &inside
			its_type := type_in_clause(g, node)
			if !is_real_type(its_type) && !is_exact && type != "bool" && (gives_number(node.children[1]) || gives_number(last(node))) && is_real_node(g, node) do its_type = {name = "Real"}
			for i in 0..<2 do branches[i] = code_as(g, node.children[i+1], its_type) or_return if is_real_type(its_type) else code_of_node(g, node.children[i+1], exactly || is_exact, wanted) or_return
			g.b = outer
			if len(inside.buf) == 0 {
				are_numbers := node.children[1].type == .Int && last(node).type == .Int && !exactly
				return fmt.aprintf("%s(%s if %s else %s)", "int" if are_numbers else "ff_it" if type == "" else "", branches[0], condition, branches[1]), true
			}
		}
		if type == "" do return "", cant_run(g, "a value with an unknown type")
		target := unique_name(g, "value")
		say(g, "%s: %s", target, type)
		code_into(g, node, fmt.aprintf("%s = ", target), exactly || is_exact) or_return
		return target, true
	case .Index:
		if known := find_code_name(g, last(node).text); known != nil && known.is_element && last(node).type == .Ident do return number(known.code, exactly, false)
		whole := code_of_node(g, first(node), wanted = code_of_type_name(type_in_clause(g, first(node)), nil) if first(node).type == .Literal else "") or_return
		text = fmt.aprintf("ff_at(%s, %s)", whole, code_of_node(g, last(node)) or_return)
		return number(text, exactly, false)
	case .Part:
		whole := code_of_node(g, first(node)) or_return
		ends := [2]string{"0", fmt.aprintf("i128(len(%s))", whole)}
		for &end, i in ends do if child := node.children[i+1]; child.type != .None do end = code_of_node(g, child, true) or_return
		return fmt.aprintf("ff_part(%s, %s, %s)", whole, ends[0], ends[1]), true
	case .Field:
		if base := first(node); base.type == .Ident && base.id == .None && find_code_name(g, base.text) == nil && is_name_of_type(base.text) do return fmt.aprintf("%s.%s", odin_name(base.text), node.text), true
		text = fmt.aprintf("ff_behind(%s).%s", code_of_node(g, first(node)) or_return, node.text)
		return number(fmt.aprintf("ff_out(%s)", text) if is_box_somewhere(node.text) else text, exactly, false)
	case .Behind:
		if known := find_code_name(g, first(node).text); known != nil && first(node).type == .Ident && strings.has_suffix(known.code, "^") do return known.code, true
		return number(fmt.aprintf("ff_behind(%s)^", code_of_node(g, first(node)) or_return), exactly, false)
	case .Address: return fmt.aprintf("new_clone(%s)", code_of_node(g, first(node)) or_return), true
	case .Variant: return number(fmt.aprintf("ff_variant(%s, %s)", code_of_node(g, first(node)) or_return, code_of_type_name(node.type_name, nil)), exactly, false)
	case .Update:
		element := code_as(g, last(node), element_type_name(type_in_clause(g, first(node)))) or_return
		return fmt.aprintf("ff_with_element(%s, %s, %s)", code_of_node(g, first(node)) or_return, code_of_node(g, node.children[1]) or_return, element), true
	case .Struct:
		base := first(node)
		if (base.type == .Ident || base.type == .Func) && find_code_name(g, base.text) == nil && is_name_of_type(base.text) { // List{...} or List(T){...}
			parts := make([]string, len(node.children) - 1)
			for set, i in node.children[1:] {
				its_type, is_in_box := "", false
				for type in verifier.types do if type.name == base.text do for field, j in type.fields {
					if field.name == set.text if set.text != "" else i == j do its_type, is_in_box = field.type, is_boxed(type, field)
				}
				value := code_as(g, first(set), {name = its_type}) or_return if is_exact_name(its_type) else code_of_node(g, first(set), wanted = without_exact_types(its_type)) or_return
				if is_in_box do value = fmt.aprintf("ff_box(%s, %s)", its_type, value)
				parts[i] = fmt.aprintf("%s = %s", set.text, value) if set.text != "" else value
			}
			name := odin_name(base.text) if base.type == .Ident else code_of_node(g, base) or_return
			return fmt.aprintf("%s{{%s}}", name, strings.join(parts, ", ")), true
		}
		target := unique_name(g, "struct")
		say(g, "%s := %s", target, code_of_node(g, base) or_return)
		for set in node.children[1:] {
			its_type := type_in_clause(g, make_node(.Field, node.line, set.text, base))
			value := code_as(g, first(set), its_type) or_return
			say(g, "ff_put_into(&%s.%s, %s)" if is_box_somewhere(set.text) else "%s.%s = %s", target, set.text, value)
		}
		return target, true
	case .Func:
		text = code_of_call(g, node, exactly) or_return
		return number(text, exactly, is_exact)
	}
	return "", cant_run(g, node.text)
}

list_of_code :: proc(g: ^Generator, nodes: []^Ast_Node, wanted := "", type := Type_Name{}) -> (text: string, ok: bool) {
	parts := make([]string, len(nodes))
	for node, i in nodes do parts[i] = code_as(g, node, type, wanted) or_return
	return strings.join(parts, ", "), true
}

// A 1 becomes an exact number if the type is one of those.
code_as :: proc(g: ^Generator, node: ^Ast_Node, type: Type_Name, wanted := "") -> (text: string, ok: bool) {
	if !is_real_type(type) do return code_of_node(g, node, wanted = wanted)
	return fmt.aprintf("%s(%s)", code_to_exact(type.name), code_of_real(g, node) or_return), true
}

is_name_of_type :: proc(name: string) -> bool {
	value := find_declaration(name)
	if value == nil do return basic_type(name) != nil
	#partial switch _ in value.derived_expr {
	case ^ast.Struct_Type, ^ast.Union_Type, ^ast.Enum_Type: return true
	}
	return names_a_type(value)
}

// Its type if the clauses say it: of a variable, of a field, of an element, and of what a func returns
type_in_clause :: proc(g: ^Generator, node: ^Ast_Node) -> (type: Type_Name) {
	#partial switch node.id {
	case .Plus, .Minus, .Times, .Divide, .Neg:
		for child in node.children do if its := type_in_clause(g, child); type.name == "" || is_real_type(its) && type.name != EXACT_COMPLEX do type = its
		return
	case .None:
	case: return
	}
	#partial switch node.type {
	case .Ident: if known := find_code_name(g, node.text); known != nil do return known.type
	case .Literal:
		if node.type_name.name != "" do return node.type_name
		type = {name = "int", is_slice = true}
		for child in node.children do if its := type_in_clause(g, child); its.name != "" && is_just_a_name(its) do type.name, type.arguments = its.name, its.arguments
	case .Let, .Part, .Update: return type_in_clause(g, first(node)) if node.type != .Let else {}
	case .Index: return element_type_name(type_in_clause(g, first(node)))
	case .If: for branch in node.children[1:] do if its := type_in_clause(g, branch); type.name == "" || is_real_type(its) do type = its
	case .Struct: return {name = first(node).text} if first(node).type == .Ident && is_name_of_type(first(node).text) else type_in_clause(g, first(node))
	case .Field:
		declared := find_declaration(type_in_clause(g, first(node)).name)
		if declared != nil do if its, is_struct := declared.derived_expr.(^ast.Struct_Type); is_struct {
			for field in its.fields.list do for name in field.names do if plain_name(name) == node.text do return read_type_name(field.type)
		}
	case .Func:
		if !is_call(node) do return
		if len(node.meanings) > 0 do return node.meanings[0].result
		if known := find_code_name(g, node.text); known != nil && known.type.is_procedure do return known.type.arguments[len(known.type.arguments)-1]
		if len(node.children) == 0 do return
		type = type_in_clause(g, first(node))
		switch node.text {
		case "old", "at", "conj":
		case "abs", "real", "imag": if type.name == EXACT_COMPLEX do return {name = "Real"}
		case "min", "max", "clamp": for child in node.children do if its := type_in_clause(g, child); is_real_type(its) do return its
		case "complex": return {name = EXACT_COMPLEX} if is_real_type(type) || is_real_type(type_in_clause(g, last(node))) else {}
		case EXACT_COMPLEX, "Real": return {name = node.text}
		case: return {}
		}
	}
	return
}

// What is in a slice, an array or a map of this type
element_type_name :: proc(type: Type_Name) -> Type_Name {
	if type.is_pointer && type.name == LIST do return type.arguments[0]
	if is_just_a_name(type) && !type.is_counted && type.counted_by == "" do return {}
	return type.inside^ if type.inside != nil else {name = type.name, arguments = type.arguments, is_pointer = type.is_pointer && (type.is_slice || type.is_map || type.length != nil)}
}

// A type of the code, or no name if nobody here asks about it
read_type_name :: proc(type: ^ast.Expr) -> (name: Type_Name) {
	inside: ^ast.Expr
	#partial switch e in type.derived_expr {
	case ^ast.Array_Type:         name, inside = {is_slice = e.len == nil, is_counted = e.len != nil}, e.elem
	case ^ast.Dynamic_Array_Type: name, inside = {is_slice = true}, e.elem
	case ^ast.Map_Type:           name, inside = {is_map = true}, e.value
	case ^ast.Pointer_Type:       name, inside = {is_pointer = true}, e.elem
	case ^ast.Call_Expr:
		name = {name = plain_name(e.expr), arguments = make([]Type_Name, len(e.args))}
		for argument, i in e.args do name.arguments[i] = read_type_name(argument)
		return
	case: return {name = plain_name(type)}
	}
	its := read_type_name(inside)
	name.name, name.arguments = its.name, its.arguments
	if !is_just_a_name(its) do name.inside = new_clone(its)
	return
}

gives_number :: proc(node: ^Ast_Node) -> bool { return node.id == .Plus || node.id == .Minus || node.id == .Times || node.id == .Divide || node.type == .Float || is_call(node) }
is_real_type :: proc(name: Type_Name) -> bool { return is_just_a_name(name) && is_exact_name(name.name) }
is_exact_name :: proc(name: string) -> bool { return name == "Real" || name == EXACT_COMPLEX && find_declaration(name) == nil }
code_to_exact :: proc(name: string) -> string { return "ff_complex" if name == EXACT_COMPLEX else "ff_real" }

// For an 'if' or a switch whose branches need statements
code_into :: proc(g: ^Generator, node: ^Ast_Node, sink: string, exactly: bool, cast_to := "", wanted := "") -> (ok: bool) {
	#partial switch node.type {
	case .If:
		say(g, "if %s {{", code_of_node(g, first(node)) or_return)
		code_into(g, node.children[1], sink, exactly, cast_to, wanted) or_return
		say(g, "}} else {{")
		code_into(g, last(node), sink, exactly, cast_to, wanted) or_return
		say(g, "}}")
		return true
	case .Let:
		say(g, "{{")
		name := unique_name(g, node.text)
		is_exact := is_exact_node(g, first(node))
		say(g, "%s := %s", name, code_of_node(g, first(node)) or_return)
		append(&g.env, Code_Name{name = node.text, code = name, is_exact = is_exact, type = type_in_clause(g, first(node))})
		defer pop(&g.env)
		code_into(g, last(node), sink, exactly, cast_to, wanted) or_return
		say(g, "}}")
		return true
	case .Switch:
		is_over_types := first(node).id == .In
		name := unique_name(g, "case")
		subject := code_of_node(g, last(first(node)) if is_over_types else first(node)) or_return
		say(g, "#partial switch %s%s {{", fmt.tprintf("%s in ", name) if is_over_types else "", subject)
		for part in node.children[1:] {
			labels := make([]string, len(variables_of(part)))
			for label, i in variables_of(part) do labels[i] = (code_of_type_name(label.type_name, nil) if label.type_name.name != "nil" else "nil") if is_over_types else code_of_node(g, label) or_return
			say(g, "case %s:", strings.join(labels, ", "))
			if is_over_types do append(&g.env, Code_Name{name = first(first(node)).text, code = name})
			code_into(g, last(part), sink, exactly, cast_to, wanted) or_return
			if is_over_types do pop(&g.env)
		}
		say(g, "}}")
		return true
	}
	text := (code_of_real(g, node) or_return) if cast_to == TO_REAL || cast_to == TO_COMPLEX else (code_of_node(g, node, exactly, wanted) or_return)
	say(g, "%s%s%s%s", sink, cast_to, text, ")" if cast_to != "" else "")
	return true
}

// Is it calculated with the numbers of running/reals.odin? In a #Real that is for the types to decide, because an index there is still an int.
is_real_node :: proc(g: ^Generator, node: ^Ast_Node) -> bool {
	if .Real in node.traversal_flags || is_real_type(type_in_clause(g, node)) do return true
	#partial switch node.id {
	case .Plus, .Minus, .Times, .Divide: return is_real_node(g, first(node)) || is_real_node(g, last(node))
	case .Neg: return is_real_node(g, first(node))
	case .None:
	case: return false
	}
	if node.type == .If do return is_real_node(g, node.children[1]) || is_real_node(g, last(node))
	if !is_call(node) do return false
	if len(node.meanings) > 0 do return is_real_type(node.meanings[0].result)
	if node.text == "old" || node.text == "abs" || node.text == "min" || node.text == "max" do for child in node.children do if is_real_node(g, child) do return true
	return node.text == "Real" || is_exact_function(node.text)
}

// 0.1 is not the float beside it here, and neither is a constant that is written like that.
code_of_real :: proc(g: ^Generator, node: ^Ast_Node) -> (text: string, ok: bool) {
	value: Value
	if node.id == .None && node.type == .Float && strings.has_suffix(node.text, "i") do return fmt.aprintf("ff_times_i(%s)", code_of_real(g, make_node(.Float, node.line, node.text[:len(node.text)-1])) or_return), true
	if node.id == .None && node.type == .Float do value = float_literal(node.text) or_else {}
	else if node.id == .None && node.type == .Ident && find_code_name(g, node.text) == nil do value = constant(identifier_expression(node.text))
	if value.ast != nil && (value.type == type_written || node.type == .Float) {
		number := value.ast if value.kind == .Real else int_to_real(value.ast)
		near, is_number := nearest_float(number, 64)
		rest, is_small := nearest_float(simplified(sub(number, float_number(near))), 64)
		if !is_number || !is_small do return "", cant_run(g, ABOUT_REALS)
		return fmt.aprintf("ff_near(%d, %d)", transmute(u64)near, transmute(u64)rest), true
	}
	return code_of_node(g, node)
}

code_of_real_operator :: proc(g: ^Generator, node: ^Ast_Node) -> (text: string, ok: bool) {
	if len(node.children) == 1 do return fmt.aprintf("ff_exact_minus(%s)", code_of_real(g, first(node)) or_return), true
	left, right := code_of_real(g, first(node)) or_return, code_of_real(g, last(node)) or_return
	#partial switch node.id {
	case .Plus:   return fmt.aprintf("ff_exact_sum(%s, %s)", left, right), true
	case .Minus:  return fmt.aprintf("ff_exact_difference(%s, %s)", left, right), true
	case .Times:  return fmt.aprintf("ff_exact_product(%s, %s)", left, right), true
	case .Divide: return fmt.aprintf("ff_exact_quotient(%s, %s)", left, right), true
	case .Eq:     return fmt.aprintf("ff_exact_same(%s, %s)", left, right), true
	case .Neq:    return fmt.aprintf("!ff_exact_same(%s, %s)", left, right), true
	case .Less, .Leq: return fmt.aprintf("ff_exact_less(%s, %s, %t)", left, right, node.id == .Leq), true
	}
	return fmt.aprintf("ff_exact_less(%s, %s, %t)", right, left, node.id == .Geq), true
}

is_real_operation :: proc(g: ^Generator, node: ^Ast_Node) -> bool {
	#partial switch node.id {
	case .Neg: return is_real_node(g, node)
	case .Plus, .Minus, .Times, .Divide, .Eq, .Neq, .Less, .Leq, .Gtr, .Geq:
		if is_exact_node(g, first(node)) || is_exact_node(g, last(node)) do return false
		for child in node.children do if child.type == .Member || child.type == .Literal || child.type == .Rune || child.type == .String || child.type == .Ident && child.text == "nil" || is_truth(g, child) do return false
		return .Real in node.traversal_flags || is_real_node(g, first(node)) || is_real_node(g, last(node))
	}
	return false
}

code_of_operator :: proc(g: ^Generator, node: ^Ast_Node, exactly: bool) -> (text: string, ok: bool) {
	op := operators[node.id].text
	if len(node.children) == 1 {
		if is_real_operation(g, node) do return code_of_real_operator(g, node)
		is_exact := exactly || is_exact_node(g, node)
		inside := code_of_node(g, first(node), is_exact && node.id == .Neg) or_return
		if node.id == .Neg && first(node).type == .Int && !is_exact do return fmt.aprintf("-%s", inside), true
		return fmt.aprintf("(%s%s)", op, inside), true
	}
	#partial switch node.id {
	case .And, .Or, .Implies:
		left := code_of_node(g, first(node)) or_return
		if node.id == .Implies do left = fmt.aprintf("!%s", left) if left[0] == '(' else fmt.aprintf("!(%s)", left)
		outer := g.b
		inside: strings.Builder
		g.b = &inside
		right := code_of_node(g, last(node)) or_return
		g.b = outer
		if len(inside.buf) == 0 do return fmt.aprintf("(%s %s %s)", left, "&&" if node.id == .And else "||", right), true
		target := unique_name(g, "truth")
		say(g, "%s := %s", target, left)
		say(g, "if %s%s {{\n%s%s = %s\n}}", "" if node.id == .And else "!", target, strings.to_string(inside), target, right)
		return target, true
	case .In, .Not_In: return fmt.aprintf("(%s %s %s)", code_of_node(g, first(node)) or_return, op, code_of_node(g, last(node)) or_return), true
	}
	if is_real_operation(g, node) do return code_of_real_operator(g, node)
	is_exact := is_exact_node(g, first(node)) || is_exact_node(g, last(node))
	is_loose := is_exact || is_loose_node(first(node)) || is_loose_node(last(node))
	#partial switch node.id {
	case .Leq, .Less:
		// 'forall x in a' has the limits of an index in it, and here x is the element itself.
		for child in node.children do if known := find_code_name(g, child.text); known != nil && known.is_element && child.type == .Ident && child.id == .None do return "true", true
	}
	#partial switch node.id {
	case .Eq, .Neq, .Less, .Leq, .Gtr, .Geq:
		// With no typed operand to fix the width, the default is int. In a
		// boolean context Odin would otherwise try to shift a bool.
		if !is_exact && contextual_word(first(node)) && contextual_word(last(node)) {
			a, b := code_of_node(g, first(node)) or_return, code_of_node(g, last(node)) or_return
			return fmt.aprintf("(int(%s) %s int(%s))", a, op, b), true
		}
	}
	#partial switch node.id {
	case .Eq, .Neq:
		left, right := code_of_node(g, first(node), is_exact) or_return, code_of_node(g, last(node), is_exact) or_return
		if first(node).type == .Literal && last(node).type != .Literal do left, right = right, left
		if is_exact || is_loose_node(first(node)) && first(node).type != .Literal || is_loose_node(last(node)) && last(node).type != .Literal || first(node).type == .String || last(node).type == .String do return fmt.aprintf("(%s %s %s)", left, op, right), true
		if is_truth(g, first(node)) && is_truth(g, last(node)) do return fmt.aprintf("(bool(%s) %s bool(%s))", left, "!=" if node.id == .Neq else "==", right), true
		return fmt.aprintf("%sff_same(%s, %s)", "!" if node.id == .Neq else "", left, right), true
	case .Less, .Leq, .Gtr, .Geq:
		if !is_loose {
			a, b := code_of_node(g, first(node)) or_return, code_of_node(g, last(node)) or_return
			if node.id == .Gtr || node.id == .Geq do a, b = b, a
			return fmt.aprintf("ff_less(%s, %s, %t)", a, b, node.id == .Leq || node.id == .Geq), true
		}
		return fmt.aprintf("(%s %s %s)", code_of_node(g, first(node), is_exact) or_return, op, code_of_node(g, last(node), is_exact) or_return), true
	}
	is_exact ||= exactly
	left := code_of_node(g, first(node), is_exact) or_return
	is_shift := node.id == .Shift_Left || node.id == .Shift_Right
	if is_shift && is_exact && first(node).type == .Int do left = fmt.aprintf("i128(%s)", left)
	right := code_of_node(g, last(node), is_exact && !is_shift) or_return
	if is_exact do #partial switch node.id {
	case .Plus:  return fmt.aprintf("ff_plus(%s, %s)", left, right), true
	case .Minus: return fmt.aprintf("ff_minus(%s, %s)", left, right), true
	case .Times: return fmt.aprintf("ff_times(%s, %s)", left, right), true
	}
	if !is_exact && contextual_word(node) do return fmt.aprintf("(%s %s %s)", left, op, fmt.aprintf("uint(%s)", right) if is_shift else right), true
	if !is_exact && (g.in_requires || g.in_check) && can_overflow(node) && first(node).type != .Int {
		name := "ff_add" if node.id == .Plus else "ff_sub" if node.id == .Minus else "ff_mul"
		piece := add_piece(g, {kind = .Overflow, line = node.line, what = text_of_new_node(node), theorem = g.theorem})
		if !g.pieces[piece].is_off do return marked(fmt.aprintf("%s%s(%s, %s, %d)", name, "" if is_loose else "_any", left, right, piece), piece), true
	}
	if !is_exact && !is_loose do #partial switch node.id {
	case .Plus:  return fmt.aprintf("ff_sum(%s, %s)", left, right), true
	case .Minus: return fmt.aprintf("ff_difference(%s, %s)", left, right), true
	case .Times: return fmt.aprintf("ff_product(%s, %s)", left, right), true
	}
	// A Nat in a struct or a slice is an i128 too, but that can't be seen here.
	a, b := left, right
	if first(node).type == .Int && node.id != .Minus do a, b = b, a
	if !is_exact && (last(node).type == .Int && !is_loose_node(first(node)) || first(node).type == .Int && !is_loose_node(last(node)) && node.id != .Minus) do #partial switch node.id {
	case .Plus:  return fmt.aprintf("ff_sum_same(%s, %s)", a, b), true
	case .Minus: return fmt.aprintf("ff_difference_same(%s, %s)", a, b), true
	case .Times: return fmt.aprintf("ff_product_same(%s, %s)", a, b), true
	}
	#partial switch node.id {
	case .Divide, .Modulo, .Mod_Floor: if last(node).type != .Int do right = fmt.aprintf("ff_not_zero(%s)", right)
	case .Shift_Left, .Shift_Right: right = fmt.aprintf("uint(%s)", right)
	}
	return fmt.aprintf("(%s %s %s)", left, op, right), true
}

// The ends of 'a <= i && i < b ==> ...', if they are written there
written_range :: proc(node, body: ^Ast_Node, name: string, later: []^Ast_Node) -> (low, high: ^Ast_Node, low_is_out, high_is_in: bool) {
	Search :: struct { name: string, later: []^Ast_Node, low, high: ^Ast_Node, low_is_out, high_is_in: bool }
	look :: proc(s: ^Search, part: ^Ast_Node) {
		if part.id == .And {
			look(s, first(part))
			look(s, last(part))
			return
		}
		if part.id != .Leq && part.id != .Less && part.id != .Geq && part.id != .Gtr do return
		a, b := first(part), last(part)
		is_strict := part.id == .Less || part.id == .Gtr
		if part.id == .Geq || part.id == .Gtr do a, b = b, a // a <= b
		is_name :: proc(s: ^Search, node: ^Ast_Node) -> bool { return node.type == .Ident && node.id == .None && node.text == s.name }
		end := a if is_name(s, b) else b
		if mentions(end, s.name) do return
		for other in s.later do if mentions(end, other.text) do return
		if is_name(s, b) && s.low == nil do s.low, s.low_is_out = a, is_strict
		if is_name(s, a) && s.high == nil do s.high, s.high_is_in = b, !is_strict
	}
	s := Search{name = name, later = later}
	if node.type == .Exists do look(&s, body)
	else if body.id == .Implies do look(&s, first(body))
	return s.low, s.high, s.low_is_out, s.high_is_in
}

code_of_quantifier :: proc(g: ^Generator, node: ^Ast_Node) -> (text: string, ok: bool) {
	truth, loop := unique_name(g, "all" if node.type == .Forall else "any"), unique_name(g, "loop")
	is_forall := node.type == .Forall
	say(g, "%s := %v", truth, is_forall)
	say(g, "%s_before, %s_lost := ff.is_lost, false", truth, truth)
	depth := len(g.env)
	defer resize(&g.env, depth)
	variables := variables_of(node)
	for variable, i in variables {
		name := unique_name(g, "k" if variable.text == "" || variable.text[0] == '#' else variable.text)
		label := fmt.tprintf("%s: ", loop) if i == 0 else ""
		entry := Code_Name{name = variable.text, code = name, type = variable.type_name}
		if variable.text != "" && variable.text[0] == '#' {
			say(g, "%sfor %s in ff_keys(%s) {{", label, name, code_of_node(g, first(last(variable))) or_return)
			entry.is_element = true
			entry.type = element_type_name(type_in_clause(g, first(last(variable))))
			append(&g.env, entry)
			continue
		}
		if whole := map_with_keys(g, node, variable.text); whole != nil {
			say(g, "%sfor %s in ff_keys(%s) {{", label, name, code_of_node(g, whole) or_return)
			entry.is_exact = is_exact_type(variable.type_name)
			append(&g.env, entry)
			continue
		}
		low, high: ^Ast_Node
		low_is_out, high_is_in: bool
		if variable.type_name.name == IN_RANGE do low, high, high_is_in = variable.children[0], last(variable), .Inclusive in variable.traversal_flags
		else if variable.type_name.name == "" || variable.type_name.name == "int" || is_exact_type(variable.type_name) do low, high, low_is_out, high_is_in = written_range(node, last(node), variable.text, variables[i:][1:])
		entry.is_exact = is_exact_type(variable.type_name)
		if high != nil && (low != nil || variable.type_name.name == "Nat") {
			entry.is_exact ||= variable.type_name.name == IN_RANGE && (is_exact_node(g, low) || is_exact_node(g, high))
			type := "i128" if entry.is_exact else "int"
			from := code_of_node(g, low, entry.is_exact) or_return if low != nil else "0"
			to := code_of_node(g, high, entry.is_exact) or_return
			say(g, "%sfor %s := %s(%s)%s; %s %s %s(%s); %s += 1 {{", label, name, type, from, " + 1" if low_is_out else "", name, "<=" if high_is_in else "<", type, to, name)
		} else if value, factor := only_value(node, variable.text); value != nil {
			entry.is_exact = true
			from, by := code_of_node(g, value, true) or_return, code_of_node(g, factor, true) or_return
			say(g, "%sfor %s in ([1]i128{{ff_quotient(%s, %s)}}) {{", label, name, from, by)
		} else {
			// Nobody can try all of them, so this can only find out that a forall is wrong.
			switch {
			case variable.type_name.name == "bool": say(g, "%sfor %s in ([2]bool{{false, true}}) {{", label, name)
			case variable.type_name.name == "" && !is_number_in(last(node), variable.text): return "", cant_run(g, "a forall about everything")
			case variable.type_name.name == "" || variable.type_name.name == "int" || is_exact_type(variable.type_name):
				say(g, "%s_lost = true", truth)
				say(g, "%sfor %s := %s(%d); %s <= 9; %s += 1 {{", label, name, "i128" if entry.is_exact else "int", 0 if variable.type_name.name == "Nat" else -3, name, name)
			case read_enum(variable.type_name.name) != nil: say(g, "%sfor %s in %s {{", label, name, odin_name(variable.type_name.name))
			case:
				type := code_of_type_name(variable.type_name, nil)
				if variable.type_name.is_procedure || strings.contains(type, "map[") do return "", cant_run(g, "a forall about everything")
				say(g, "%s_lost = true", truth)
				say(g, "%sfor _ in 0..<20 {{\n%s: %s\nff_make%s(&%s)", label, name, type, "_natural" if is_about_naturals(variable.type_name) else "", name)
			}
		}
		append(&g.env, entry)
	}
	say(g, "ff_step()\nff.is_lost = false")
	if g.in_requires do say(g, "ff.overflow_in_requires = 0")
	body := code_of_node(g, last(node)) or_return
	say(g, "if %s%s && !ff.is_lost {{\n%s = %v\nbreak %s\n}}", "!" if is_forall else "", body, truth, !is_forall, loop)
	say(g, "%s_lost ||= ff.is_lost", truth)
	for _ in variables do say(g, "}}")
	say(g, "ff.is_lost = %s_before || %s%s && %s_lost", truth, "" if is_forall else "!", truth, truth)
	return truth, true
}

// 'forall k :: k in m ==> ...' and 'exists k :: k in m && ...' are only about the keys of m.
map_with_keys :: proc(g: ^Generator, node: ^Ast_Node, name: string) -> ^Ast_Node {
	is_map :: proc(g: ^Generator, node: ^Ast_Node) -> bool {
		whole := first(node) if node.type == .Behind || node.type == .Func && node.text == "old" else node
		if find_code_name(g, whole.text) == nil && whole.type == .Ident do for param in g.theorem.params do if param.name == whole.text do return is_map_type(param.type)
		return type_in_clause(g, whole).is_map
	}
	said := last(node)
	if node.type == .Forall && said.id != .Implies do return nil
	for part in conjuncts_of_node(first(said) if node.type == .Forall else said) do if part.id == .In && first(part).type == .Ident && first(part).text == name && is_map(g, last(part)) {
		for variable in variables_of(node) do if mentions(last(part), variable.text) do return nil
		return last(part)
	}
	return nil
}

// 'exists k :: n == d * k' is only about n / d
only_value :: proc(node: ^Ast_Node, name: string) -> (value, factor: ^Ast_Node) {
	if node.type != .Exists || len(variables_of(node)) != 1 || last(node).id != .Eq do return
	for side, i in last(node).children do if other := last(node).children[1 - i]; side.id == .Times && !mentions(other, name) {
		for part, j in side.children do if part.type == .Ident && part.id == .None && part.text == name && !mentions(side.children[1 - j], name) do return other, side.children[1 - j]
	}
	return
}

// An index is a number for sure, and what is compared with one or added to one as well.
is_number_in :: proc(body: ^Ast_Node, name: string) -> bool {
	for node in nodes_in(body) {
		if node.type == .Index && last(node).type == .Ident && last(node).text == name do return true
		#partial switch node.id {
		case .Plus, .Minus, .Times, .Divide, .Modulo, .Leq, .Less, .Geq, .Gtr: for child in node.children do if child.type == .Ident && child.id == .None && child.text == name do return true
		}
	}
	return false
}

code_of_call :: proc(g: ^Generator, node: ^Ast_Node, exactly: bool) -> (text: string, ok: bool) {
	name := node.text
	if name == "floor_zahl" && len(node.meanings) == 0 && find_declaration(name) == nil {
		return "", cant_run(g, "the exact floor of a Real")
	}
	if ieee_predicate(name) && len(node.meanings) == 0 && find_declaration(name) == nil && len(node.children) == 1 {
		return fmt.aprintf("ff_%s(%s)", name, code_of_node(g, first(node)) or_return), true
	}
	switch name {
	case "old":
		if g.in_requires || g.is_at_entry do return code_of_node(g, first(node), exactly && is_exact_node(g, first(node)))
		depth := len(g.env)
		defer resize(&g.env, depth)
		for param in g.theorem.params if g.theorem.lit != nil else nil do if mentions(first(node), param.name) {
			add_once(&g.olds, param.name)
			append(&g.env, Code_Name{name = param.name, code = name_of_old(param.name)})
		}
		for ghost in verifier.ghosts do if mentions(first(node), ghost.name) {
			add_once(&g.olds, ghost.name)
			append(&g.env, Code_Name{name = ghost.name, code = name_of_old(ghost.name), is_exact = is_exact_type(ghost.type), type = ghost.type})
		}
		return code_of_node(g, first(node), exactly && is_exact_node(g, first(node)))
	case "at":
		depth := len(g.env)
		defer resize(&g.env, depth)
		for part in nodes_in(first(node)) do if part.type == .Ident && part.id == .None {
			known := find_code_name(g, part.text)
			append(&g.env, Code_Name{name = part.text, code = fmt.aprintf("ff_at_%s_%s", last(node).text, part.text), is_exact = known != nil && known.is_exact, type = known.type if known != nil else {}})
		}
		return code_of_node(g, first(node), exactly && is_exact_node(g, first(node)))
	case "Zahl", "Nat":
		inside := first(node) // it is calculated as in Odin, and then it is exact
		if can_overflow(inside) && !is_exact_node(g, inside) && !contextual_word(inside) do return fmt.aprintf("i128(%s)", code_of_node(g, inside) or_return), true
		return code_of_node(g, inside, true)
	case "Real", EXACT_COMPLEX: if is_exact_name(name) do return fmt.aprintf("%s(%s)", code_to_exact(name), code_of_real(g, first(node)) or_return), true
	case "is_disjoint": return fmt.aprintf("ff_is_disjoint(%s)", list_of_code(g, node.children[:]) or_return), true
	case "is_pure": if len(node.meanings) == 0 && len(node.children) == 1 do return fmt.aprintf("ff_is_pure(%s)", code_of_node(g, first(node)) or_return), true
	case "seen": if len(node.meanings) == 0 && len(node.children) == 1 {
		name := text_of_node(first(node).children[0] if first(node).type == .Behind else first(node))
		known := find_code_name(g, fmt.tprintf("%s%s", SEEN, name))
		return known.code if known != nil else "", known != nil || cant_run(g, "what a loop has seen, outside of its invariants")
	}
	case "is_strict_weak_order": if len(node.meanings) > 0 && node.meanings[0].is_built_in do return "true", true
	}
	if name == CALLED do return fmt.aprintf("%s(%s)", code_of_node(g, first(node)) or_return, list_of_code(g, node.children[1:]) or_return), true
	theorem := g.theorem
	if g.in_ensures && theorem.has_result && name == theorem.key && len(node.children) == len(theorem.params) {
		is_result := true
		for argument, i in node.children do is_result &&= argument.type == .Ident && argument.text == theorem.params[i].name
		if is_result do if known := find_code_name(g, "result"); known != nil do return known.code, true
	}
	if known := find_code_name(g, name); known != nil || len(node.meanings) == 0 && theorem.lit != nil && slice.any_of_proc(theorem.params, proc(param: Param) -> bool { return param.type != nil && param.type.kind == .Procedure }) && find_declaration(name) == nil && !is_built_in_call(name) {
		return fmt.aprintf("%s(%s)", known.code if known != nil else name, list_of_code(g, node.children[:]) or_return), true
	}
	if len(node.meanings) > 0 {
		arguments := make([]string, len(node.children))
		pred := node.meanings[0]
		for &argument, i in arguments {
			if is_real_type(pred.types[i]) {
				argument = code_as(g, node.children[i], pred.types[i]) or_return
				continue
			}
			argument = code_of_node(g, node.children[i], is_exact_type(pred.types[i]), "" if pred.types[i].is_polymorphic else code_of_type_name(pred.types[i], nil)) or_return
			if pred.types[i].name == "int" && is_just_a_name(pred.types[i]) && is_exact_node(g, node.children[i]) do argument = fmt.aprintf("int(%s)", argument)
			if pred.types[i].is_slice || gives_element(pred, i) || pred.is_built_in && name == "sum" do argument = fmt.aprintf("ff_list(%s)", argument)
		}
		called := name_of_pred(g, pred) or_return
		if len(node.meanings) > 1 {
			names := make([]string, len(node.meanings))
			for meaning, i in node.meanings do names[i] = name_of_pred(g, meaning) or_return
			slice.sort(names)
			called = fmt.aprintf("ff_group_%s", strings.join(names, "_"))
			line := fmt.tprintf("%s :: proc{{%s}}\n", called, strings.join(names, ", "))
			if !strings.contains(strings.to_string(g.extra), line) do strings.write_string(&g.extra, line)
		}
		return fmt.aprintf("%s(%s)", called, strings.join(arguments, ", ")), true
	}
	lists :: proc(g: ^Generator, name: string, node: ^Ast_Node, count: int) -> (text: string, ok: bool) {
		parts := make([]string, len(node.children))
		for child, i in node.children do parts[i] = fmt.aprintf("ff_list(%s)" if i < count else "int(%s)" if name != "ff_count" || i > 1 else "%s", code_of_node(g, child) or_return)
		return fmt.aprintf("%s(%s)", name, strings.join(parts, ", ")), true
	}
	if is_exact_function(name) && len(node.children) == 1 && find_declaration(name) == nil do return fmt.aprintf("ff_exact_%s(%s)", name, code_of_real(g, first(node)) or_return), true
	if is_real_node(g, node) && find_declaration(name) == nil do switch name {
	case "f16", "f32", "f64", "complex32", "complex64", "complex128": return fmt.aprintf("ff_rounded(%s, %s)", name, code_of_real(g, first(node)) or_return), true
	case "abs", "real", "imag", "conj": return fmt.aprintf("ff_exact_%s(%s)", name, code_of_real(g, first(node)) or_return), true
	case "complex": if len(node.children) == 2 do return fmt.aprintf("ff_exact_complex(%s, %s)", code_of_real(g, first(node)) or_return, code_of_real(g, last(node)) or_return), true
	case "min", "max": if len(node.children) == 2 do return fmt.aprintf("ff_exact_%s(%s, %s)", name, code_of_real(g, first(node)) or_return, code_of_real(g, last(node)) or_return), true
	}
	switch name {
	case "is_permutation": return lists(g, "ff_is_permutation", node, 2)
	case "is_swapped":     return lists(g, "ff_is_swapped", node, 2)
	case "count_equal":    return lists(g, "ff_count", node, 1)
	case "with_element":   return fmt.aprintf("ff_with_element(%s)", list_of_code(g, node.children[:]) or_return), true
	case "min", "max", "clamp", "abs":
		is_exact := is_exact_node(g, node)
		parts := make([]string, len(node.children))
		for child, i in node.children do parts[i] = code_of_node(g, child, is_exact) or_return
		return fmt.aprintf("%s(%s)", name, strings.join(parts, ", ")), true
	}
	if g.in_body && theorem.lemma == nil && name == theorem.key do return "", cant_run(g, "a clause that calls its own procedure")
	arguments := make([]string, len(node.children))
	called := find_procedure(name)
	for &argument, i in arguments {
		argument = code_of_node(g, node.children[i]) or_return
		if called != nil && i < len(called.params) && called.params[i].type != nil && called.params[i].type.kind == .Int && is_exact_node(g, node.children[i]) do argument = fmt.aprintf("int(%s)", argument)
	}
	switch name {
	case "count_ones", "count_trailing_zeros", "count_leading_zeros", "byte_swap": if find_declaration(name) == nil do return fmt.aprintf("ff_%s(%s)", name, arguments[0]), true
	}
	return fmt.aprintf("%s(%s)", odin_name(name), strings.join(arguments, ", ")), true
}

code_of_type_name :: proc(name: Type_Name, poly: ^map[string]bool) -> string {
	if name.is_pointer && name.name == LIST do return fmt.aprintf("[]%s", code_of_type_name(name.arguments[0], poly))
	base := name.name
	if name.inside != nil do base = code_of_type_name(name.inside^, poly)
	else do switch base {
	case "Zahl", "Nat": base = "i128"
	case "Real", EXACT_COMPLEX: base = fmt.aprintf("FF_%s", base) if is_exact_name(base) else odin_name(base)
	case: base = odin_name(base)
	}
	if name.is_procedure {
		parts := make([]string, len(name.arguments) - 1)
		for &part, i in parts do part = fmt.aprintf("_: %s", code_of_type_name(name.arguments[i], poly))
		return fmt.aprintf("proc(%s) -> %s", strings.join(parts, ", "), code_of_type_name(name.arguments[len(parts)], poly))
	}
	if name.is_polymorphic {
		if poly == nil do base = "int"
		else {
			if !poly[base] do base = fmt.aprintf("$%s", base)
			poly[name.name] = true
		}
	}
	if len(name.arguments) > 0 {
		parts := make([]string, len(name.arguments))
		for &part, i in parts do part = code_of_type_name(name.arguments[i], poly)
		base = fmt.aprintf("%s(%s)", base, strings.join(parts, ", "))
	}
	key := code_of_type_name(name.key^, poly) if name.key != nil else "int"
	return fmt.aprintf("%s%s%s%s%s", "[]" if name.is_slice || name.is_elements else "[?]" if name.is_counted else "", fmt.tprintf("[%s]", odin_name(name.length.text)) if name.length != nil else "", fmt.tprintf("map[%s]", key) if name.is_map else "", "^" if name.is_pointer else "", base)
}

name_of_pred :: proc(g: ^Generator, pred: ^Pred) -> (name: string, ok: bool) {
	if pred not_in g.preds {
		piece := add_piece(g, {kind = .Pred, pred = pred, line = pred.place.line, what = pred.name})
		g.preds[pred] = piece
		append(&g.waiting, pred)
	}
	piece := g.preds[pred]
	if pred.is_set do return "", cant_run(g, fmt.tprintf("the pred '%s' uses itself, and nothing in it gets smaller, so a run could go on forever. A 'decreases' says what does", pred.name))
	if g.pieces[piece].is_off || pred.body == nil do return "", cant_run(g, fmt.tprintf("the pred '%s' %s", pred.name, g.pieces[piece].why if g.pieces[piece].is_off else "has no body: a pred is 'name :: pred(parameters) -> type { expression }', and one with no braces is only a declaration for an axiom to talk about"))
	return fmt.aprintf("ff_pred_%d_%s", piece, odin_name(name_in_file(pred.name))), true
}

without_dollars :: proc(text: string) -> string { text, _ := strings.replace_all(text, "$", ""); return text }
decls_of :: proc(tree: ^ast.File) -> []^ast.Value_Decl {
	found: [dynamic]^ast.Value_Decl
	for declaration in tree.decls do if value_decl, is_one := declaration.derived_stmt.(^ast.Value_Decl); is_one do append(&found, value_decl)
	return found[:]
}

source_text :: proc(from, to: int) -> string { return verifier.file.src[from:to] }
text_of_code :: proc(node: ^ast.Node) -> string { return source_text(node.pos.offset, node.end.offset) }
