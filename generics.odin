package main

import "core:fmt"
import "core:odin/ast"
import "core:path/filepath"
import "core:slice"
import "core:strings"
import "z3"

/*
GENERICS IN CLAUSES

	count :: func(a: []$T, x: T) -> Nat { ... }
	fits :: pred(x: $T, $N: int) where intrinsics.type_is_unsigned(T), N <= 64 { ... }
	size :: func{size_of_name, size_of_list}

They are what they are in Odin: $T is found from the arguments, a pred or a func exists once for each of its types, the 'where' says for which ones, and
of a group it is the one whose types fit. What belongs to these names is in verifier.type_names, also the number that $N is.
*/

// A lemma is proved for every T that its 'where' lets through, and with a number one can calculate.
is_any_integer :: proc(lemma: ^Pred, name: string) -> bool {
	is_said :: proc(condition: ^ast.Expr, name: string) -> bool {
		both, is_both := strip_parens(condition).derived_expr.(^ast.Binary_Expr)
		if is_both && both.op.kind == .Cmp_And do return is_said(both.left, name) || is_said(both.right, name)
		return name_of_integer(condition) == name
	}
	for condition in lemma.conditions do if is_said(condition, name) do return true
	return false
}

// Is the 'where' true for the types that the names have now?
holds_where :: proc(pred: ^Pred) -> (holds, is_understood: bool) {
	for condition in pred.conditions do if !(is_so(condition) or_return) do return false, true
	return true, true
}

is_so :: proc(condition: ^ast.Expr) -> (holds, is_understood: bool) {
	#partial switch e in strip_parens(condition).derived_expr {
	case ^ast.Unary_Expr: if e.op.kind == .Not do return !(is_so(e.expr) or_return), true
	case ^ast.Call_Expr:
		selector := strip_parens(e.expr).derived_expr.(^ast.Selector_Expr) or_return
		if plain_name(selector.expr) != "intrinsics" || len(e.args) != 1 do return
		return is_of_kind(type_in_where(e.args[0]) or_return, selector.field.name)
	case ^ast.Binary_Expr:
		if e.op.kind == .Cmp_And || e.op.kind == .Cmp_Or {
			left, right := is_so(e.left) or_return, is_so(e.right) or_return
			return left && right if e.op.kind == .Cmp_And else left || right, true
		}
		if a, is_number := number_in_where(e.left); is_number {
			b := number_in_where(e.right) or_return
			#partial switch e.op.kind {
			case .Cmp_Eq: return a == b, true
			case .Not_Eq: return a != b, true
			case .Lt:     return a < b, true
			case .Lt_Eq:  return a <= b, true
			case .Gt:     return a > b, true
			case .Gt_Eq:  return a >= b, true
			}
			return
		}
		a, b := type_in_where(e.left) or_return, type_in_where(e.right) or_return
		return a == b if e.op.kind == .Cmp_Eq else a != b, e.op.kind == .Cmp_Eq || e.op.kind == .Not_Eq
	}
	return
}

type_in_where :: proc(expression: ^ast.Expr) -> (type: ^Type, ok: bool) {
	if known := verifier.type_names[plain_name(expression)]; known != nil {
		_, is_number := number_of_type(known)
		return known, !is_number
	}
	be_quiet()
	return read_type(expression, expression.pos)
}

number_in_where :: proc(expression: ^ast.Expr) -> (n: int, ok: bool) {
	if n, ok = number_of_type(verifier.type_names[plain_name(expression)]); ok do return
	#partial switch e in strip_parens(expression).derived_expr {
	case ^ast.Basic_Lit, ^ast.Ident:
		be_quiet()
		value := constant(expression)
		if value.ast == nil do return
		number := known_number(value.ast) or_return
		return int(number), true
	case ^ast.Binary_Expr:
		a, b := number_in_where(e.left) or_return, number_in_where(e.right) or_return
		#partial switch e.op.kind {
		case .Add: return a + b, true
		case .Sub: return a - b, true
		case .Mul: return a * b, true
		}
	}
	return
}

// intrinsics.type_is_integer and its relatives
is_of_kind :: proc(type: ^Type, name: string) -> (holds, is_understood: bool) {
	is_integer := is_integer_type(type)
	is_text := type.kind == .String
	switch name {
	case "type_is_integer":         return is_integer, true
	case "type_is_unsigned":        return is_integer && type.kind == .Sized && !type.is_signed, true
	case "type_is_float":           return is_float(type), true
	case "type_is_complex":         return is_complex(type), true
	case "type_is_numeric":         return is_integer || type.kind == .Real || is_complex(type), true
	case "type_is_ordered":         return is_integer || type.kind == .Real || is_text || type.kind == .Enum || type.kind == .Pointer, true
	case "type_is_ordered_numeric": return is_integer || type.kind == .Real, true
	case "type_is_boolean":         return type.kind == .Bool, true
	case "type_is_string":          return is_text, true
	case "type_is_enum":            return type.kind == .Enum, true
	case "type_is_slice":           return type.kind == .Slice && !type.is_dynamic, true
	case "type_is_dynamic_array":   return type.kind == .Slice && type.is_dynamic, true
	case "type_is_array":           return type.kind == .Array && type.enumeration == nil, true
	case "type_is_map":             return is_map_type(type), true
	case "type_is_pointer":         return type.kind == .Pointer, true
	case "type_is_struct":          return type.kind == .Record && !is_map_type(type) && !is_complex(type), true
	case "type_is_union":           return type.kind == .Union, true
	case "type_is_bit_set":         return type.kind == .Bit_Set, true
	case "type_is_proc":            return type.kind == .Procedure, true
	}
	return
}

// A literal can take its type from the other operand. A typed parameter keeps
// its type even when substitution or constant folding gives Z3 a numeral.
fixed_number_type :: proc(x: Value) -> ^Type {
	if x.type == nil || x.is_untyped do return nil
	if is_integer_type(x.type) && !is_exact(x) || is_float(x.type) do return x.type
	return nil
}

is_mixed :: proc(left, right: Value) -> bool {
	a, b := fixed_number_type(left), fixed_number_type(right)
	return a != nil && b != nil && a != b && !(a.kind == .Int && b.kind == .Int)
}

// a == 1.5 for an int. What is written as 2.0 fits in one.
is_no_integer :: proc(number, other: Value) -> bool {
	if number.type != type_written || fixed_number_type(other) == nil || !is_integer_type(other.type) do return false
	if !is_number(number.ast) do return false
	return strings.contains(string(z3.get_numeral_string(z3_context, number.ast)), "/")
}

mixed_error :: proc(node, a, b: ^Ast_Node, left, right: Value) -> (ok: bool) {
	wider, other := left, b
	if left.kind != .Real && (right.kind == .Real || right.kind == .Int || left.kind != .Int && right.length > left.length) || left.kind == .Real && right.kind == .Real && right.length > left.length do wider, other = right, a
	// u8(x) of a negative x is another number, and int(x) never is.
	if left.kind != .Real && right.kind != .Real && left.type != nil && right.type != nil && is_integer_type(left.type) && is_integer_type(right.type) && left.type.is_signed != right.type.is_signed && max(left.length, right.length) < 64 {
		return clause_error(node, "'%s' is %s and '%s' is %s, so both need a conversion, like int(%s) and int(%s)", text_of_node(a), kind_of(left), text_of_node(b), kind_of(right), text_of_node(a), text_of_node(b))
	}
	return clause_error(node, "'%s' is %s and '%s' is %s, so one of them needs a conversion as in Odin, like %s(%s)", text_of_node(a), kind_of(left), text_of_node(b), kind_of(right), kind_of(wider), text_of_node(other))
}

names_something :: proc(definitions: Definitions, name: string) -> bool {
	for list in ([3][]^Pred{definitions.preds[:], definitions.lemmas[:], definitions.groups[:]}) do for one in list do if one.name == name do return true
	return false
}

// 'use sizes(a)' for sizes :: lemma{size_of_list, size_of_queue} is about the first one whose types fit.
choose_lemma :: proc(clause: Clause, scope: ^Scope) {
	node := clause.prop
	inner := scope^
	bound := slice.clone_to_dynamic(scope.bound[:])
	be_quiet()
	for node.type == .Forall || node.id == .Implies {
		if node.type == .Forall do for var in variables_of(node) {
			type, is_known := type_int, true
			if var.type_name.name != IN_RANGE do type, is_known = named_type(var, var.type_name, allow_slice = true)
			if is_known do append(&bound, Binding{name = var.text, value = variable_value(type, fresh_constant(var.text, sort_of(type)))})
		}
		node = last(node)
	}
	inner.bound = bound
	if is_call(node) do for group in verifier.groups do if group.name == node.text do for member in group.body.children do for lemma in verifier.lemmas do if lemma.name == member.text && len(lemma.params) == len(node.children) {
		args := make([]Value, len(node.children))
		fits := true
		for arg, i in node.children {
			arg_ok: bool
			args[i], arg_ok = evaluate_argument(arg, i, {lemma}, &inner)
			fits &&= arg_ok
		}
		if !fits do continue
		keep_type_names()
		if lemma.is_polymorphic do verifier.type_names = match_types(lemma, args)
		if lemma.is_polymorphic && (!are_known(lemma) || !(holds_where(lemma) or_else false)) do continue
		for arg, i in args {
			type, is_known := named_type(lemma.place, lemma.types[i], allow_slice = true)
			if is_known do _, is_known = coerce(arg, type)
			fits &&= is_known
		}
		if fits {
			node.text = lemma.name
			return
		}
	}
}

/*
WHAT NOBODY USES

A pred is understood where a clause uses it. The others have to be right as well, like a procedure in Odin that nobody calls, so for each file with such
ones there is one theorem more that only looks at what is in them. What is generic is checked for the types that it is used with, as Odin does it.
*/
DEFINITIONS :: "the definitions"

unused_definitions :: proc() -> []^Theorem {
	used: map[^Pred]bool
	look_into :: proc(used: ^map[^Pred]bool, node: ^Ast_Node) {
		if node != nil do for part in nodes_in(node) do for pred in part.meanings do if !used[pred] {
			used[pred] = true
			for inner in ([3]^Ast_Node{pred.body, pred.requires, pred.decreases}) do look_into(used, inner)
		}
	}
	for list in ([2][]^Pred{verifier.lemmas[:], verifier.axioms[:]}) do for one in list {
		look_into(&used, one.body)
		for clause in one.hints do look_into(&used, clause.prop)
	}
	for theorem in verifier.procs {
		for clause in theorem.spec.clauses do look_into(&used, clause.prop)
		for _, spec in theorem.loops do for clause in spec.clauses do look_into(&used, clause.prop)
		for ghost in theorem.ghosts do for clause in ghost.clauses do look_into(&used, clause.prop)
	}
	for invariant in verifier.type_invariants do for clause in invariant.clauses do look_into(&used, clause.prop)
	found: [dynamic]^Theorem
	for pred in verifier.preds do if !used[pred] && !pred.is_built_in && !pred.is_polymorphic && source_of(pred.place.line).is_asked {
		source := source_of(pred.place.line)
		theorem: ^Theorem
		for other in found do if source_of(other.lemma.place.line) == source do theorem = other
		if theorem == nil {
			theorem = new(Theorem)
			theorem.key, theorem.name = fmt.aprintf("%s@%s", DEFINITIONS, filepath.stem(source.path)), DEFINITIONS
			theorem.lemma = new_clone(Pred{name = DEFINITIONS, place = pred.place, text = DEFINITIONS, body = make_node(.List, pred.place.line, "")})
			theorem.is_about_definitions = true
			append(&found, theorem)
		}
		call := make_call(pred.place.line, pred.name, pred.params[:len(pred.params) - len(pred.lengths) - len(pred.columns)])
		call.meanings = slice.clone([]^Pred{pred})
		append(&theorem.lemma.body.children, call)
	}
	return found[:]
}

execute_definitions :: proc() -> (ok: bool) {
	ok = true
	for call in verifier.theorem.lemma.body.children {
		pred, state := call.meanings[0], State{path = true_formula}
		for _, i in call.children {
			written := pred.types[i]
			if written.is_elements do written.is_elements, written.is_slice = false, true // see find_groups()
			type, is_known := named_type(pred.place, written, allow_slice = true)
			if !is_known {
				detail("in the %s '%s'", "pred" if pred.result.name == "bool" else "func", pred.name)
				return false
			}
			append(&state.env, Binding{name = pred.params[i], value = fresh(&state, pred.params[i], type)})
		}
		scope := Scope{theorem = verifier.theorem, env = with_ghosts(state.env[:], fresh_ghosts(&state))}
		if pred.requires != nil do if _, is_right := evaluate_node(pred.requires, &scope); !is_right do ok = false
		if _, is_right := evaluate_node(call, &scope); !is_right do ok = false
	}
	return
}
