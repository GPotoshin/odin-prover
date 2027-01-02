package main

import "core:fmt"
import "core:slice"
import "core:strconv"
import "core:strings"
import "z3"

narrow_meanings :: proc(pred: ^Pred) {
	Variable_Type :: struct {
		name: string,
		type: ^Type,
	}
	type_of_node :: proc(node: ^Ast_Node, variables: []Variable_Type) -> ^Type {
		#partial switch node.type {
		case .Ident: #reverse for variable in variables do if variable.name == node.text do return variable.type
		case .Field:
			type := type_of_node(first(node), variables)
			if type == nil || type.kind != .Pointer && !has_fields(type) do return nil
			if position := find_field(type.record, node.text); position >= 0 do return type.record.fields[position].type
		case .Index: if type := type_of_node(first(node), variables); type != nil && (type.kind == .Slice || type.kind == .Array) do return type.element
		case .Part:  return type_of_node(first(node), variables)
		}
		return nil
	}
	is_like :: proc(type, wanted: ^Type) -> bool {
		if wanted.kind == .Map do return type.element == wanted.element
		return type == wanted || type.kind == .Int && (wanted.kind == .Int || wanted.kind == .Sized)
	}
	narrow :: proc(node: ^Ast_Node, variables: ^[dynamic]Variable_Type) {
		before := len(variables)
		defer resize(variables, before)
		if node.type == .Let do append(variables, Variable_Type{name = node.text})
		for child in node.children {
			narrow(child, variables)
			if child.type != .Var do continue
			type, _ := named_type(child, child.type_name)
			append(variables, Variable_Type{child.text, type})
		}
		if node.type != .Func || len(node.meanings) < 2 do return
		left: [dynamic]^Pred
		is_known := false
		for pred in node.meanings {
			fits := true
			for name, i in pred.types {
				if name.name != "" do if type := type_of_node(node.children[i], variables[:]); type != nil {
					is_known = true
					if wanted, ok := named_type(pred.place, name, allow_slice = true); ok do fits &&= is_like(type, wanted)
					else if pred.is_polymorphic { // no T makes a ^List out of a []T
						args := make([]Value, len(pred.types))
						args[i].type = type
						known := match_types(pred, args)
						if name.is_polymorphic do fits &&= name.name in known
					}
				}
			}
			if fits do append(&left, pred)
		}
		is_own := false
		for pred in left do is_own ||= !pred.is_built_in
		if is_own do #reverse for pred, i in left do if pred.is_built_in && !is_known do ordered_remove(&left, i) // whoever defines a sum means that one
		if len(left) > 0 do node.meanings = left[:]
	}
	if pred.body == nil do return
	be_quiet()
	variables: [dynamic]Variable_Type
	for name, i in pred.params {
		type: ^Type
		if pred.types[i].name != "" do type, _ = named_type(pred.place, pred.types[i], allow_slice = true)
		append(&variables, Variable_Type{name, type})
	}
	if pred.is_built_in do for node in nodes_in(pred.body) do if len(node.meanings) > 1 { // it means itself, whoever else has the name
		own: [dynamic]^Pred
		for other in node.meanings do if other.is_built_in do append(&own, other)
		if len(own) > 0 do node.meanings = own[:]
	}
	narrow(pred.body, &variables)
	for clause in pred.hints do narrow(clause.prop, &variables)
}

find_groups :: proc(preds: []^Pred) {
	all_used :: proc(from: ^Pred) -> []^Pred {
		used := slice.clone_to_dynamic(from.uses[:])
		for i := 0; i < len(used); i += 1 do for next in used[i].uses do add_once(&used, next)
		return used[:]
	}
	for pred in preds do for node in nodes_in(pred.body) do if node.type != .Ident || !slice.contains(pred.params[:], node.text) do for other in node.meanings do add_once(&pred.uses, other)
	defer for pred in preds do if pred.recursive && !pred.is_opaque {
		pred.is_set = true
		for member in pred.group {
			pred.is_set &&= member.decreases == nil && member.body != nil && member.result.name == "bool"
			for _, i in member.params do pred.is_set &&= !shrinks(member.body, member, i) || is_into_heap(member, i)
		}
	}
	for pred in preds {
		there := all_used(pred)
		pred.recursive = slice.contains(there, pred)
		if pred.recursive do for other in preds do if slice.contains(there, other) && slice.contains(all_used(other), pred) do append(&pred.group, other)
		if len(pred.group) > 1 do guess_for_group(pred.group[:])
		else if pred.recursive do guess_lengths(pred)
		if !pred.recursive && pred.is_opaque {
			pred.recursive = true
			append(&pred.group, pred)
		} else do pred.is_opaque = false
		if pred.recursive do for type in pred.types do pred.is_polymorphic ||= type.is_procedure
		if pred.recursive do for i in 0..<len(pred.types) do if pred.types[i].is_slice {
			pred.types[i].is_slice, pred.types[i].is_elements = false, true
			uses_length := false
			for member in pred.group do uses_length ||= reads_length(member, pred.params[i])
			if !uses_length do continue
			append(&pred.params, length_name(pred.params[i]))
			append(&pred.types, Type_Name{name = "int"})
			append(&pred.lengths, i)
		}
	}
	for pred in preds do if pred.recursive do find_columns(pred, all_used(pred))
}

is_into_heap :: proc(pred: ^Pred, i: int) -> bool {
	if !pred.types[i].is_pointer do return false
	be_quiet()
	type, ok := named_type(pred.place, pred.types[i], allow_slice = true)
	return ok && heap_pointer(type)
}

/*
is_tree :: pred(x: ^Node) { x == nil || is_tree(x.left) && is_tree(x.right) }, where left and right have the tag for the heap

It depends on the whole heap, but only on these two columns, so they are parameters too. A write to another field changes nothing about it then. The
heap can have a circle, so nothing gets smaller, and without a 'decreases' it is the least set that fits, see declare_set().
*/
find_columns :: proc(pred: ^Pred, used: []^Pred) {
	is_about_heap := false
	for _, i in pred.types do is_about_heap ||= is_into_heap(pred, i)
	for other in used do for _, i in other.types do is_about_heap ||= is_into_heap(other, i)
	if !is_about_heap do return
	for column in verifier.heap_columns {
		is_read := column.field == "#cells"
		for other in used do for node in nodes_in(other.body) do if node.type == .Field do is_read ||= column.field == node.text || strings.contains(column.name, fmt.tprintf(".%s", node.text))
		if is_read && !strings.has_suffix(column.name, "#false") do append(&pred.columns, column.name)
	}
	for name in pred.columns {
		append(&pred.params, name)
		append(&pred.types, Type_Name{})
	}
}

type_of_column :: proc(name: string) -> ^Type {
	for column in verifier.heap_columns do if column.name == name do return column.type
	return nil
}

// Also if it's another pred that does it, like is_in(x, a)
reads_length :: proc(pred: ^Pred, param: string, depth := 0) -> bool {
	is_param :: proc(node: ^Ast_Node, param: string) -> bool { return node.type == .Ident && node.text == param }
	if pred.decreases != nil do for node in nodes_in(pred.decreases) do if node.type == .Func && node.text == "len" && mentions(node, param) do return true
	for node in nodes_in(pred.body) do if (node.id == .Eq || node.id == .Neq) && (is_param(first(node), param) || is_param(last(node), param)) || node.type == .Part && is_param(first(node), param) do return true
	for node in nodes_in(pred.body) do if node.type == .Func && depth < 5 {
		if node.text == "len" && mentions(node, param) do return true
		for child, i in node.children do if child.type == .Ident && child.text == param do for other in node.meanings {
			if !slice.contains(pred.group[:], other) && i < len(other.params) && reads_length(other, other.params[i], depth + 1) do return true
		}
	}
	return false
}

unknowns :: proc(types: []^Type) -> []Term {
	all := make([]Term, len(types))
	for &one, i in all do one = fresh_constant("x", sort_of(types[i]))
	return all
}

places_of :: proc(types: []^Type) -> []Term {
	all := make([]Term, len(types))
	for &one, i in all do one = z3.mk_bound(z3_context, u32(i), sort_of(types[i]))
	return all
}

versions_of :: proc(pred: ^Pred) -> [2]^z3.Func_Decl { return {pred.open_declaration, pred.closed_declaration} }

@(deferred_out = restore_type_names)
keep_type_names :: proc() -> map[string]^Type { return verifier.type_names }
restore_type_names :: proc(names: map[string]^Type) { verifier.type_names = names }

// The names of the types that a theorem brings with it. It is copied and not handed over, because a map header that is
// assigned shares its buckets with the one it came from, and Odin frees the old buckets when either side grows
// (base/runtime/dynamic_map_internal.odin, map_rehash_dynamic then map_free_dynamic). Two headers over one map is then
// a use-after-free, and its symptom is the 'unable to insert into a map' panic, or entries that vanish silently.
copy_of :: proc(from: map[$K]$V) -> (to: map[K]V) { for key, value in from do to[key] = value; return }

// In the definition of a pred a slice is a map and another parameter with its length.
with_its_length :: proc(value: Value, node: ^Ast_Node, scope: ^Scope) -> Value {
	length := lookup(scope.env, length_name(node.text)) if value.type != nil && value.kind == .Map && node.type == .Ident && lookup(scope.bound[:], node.text) == nil else nil
	return {type = unique_type({kind = .Slice, element = value.type.element}), ast = value.ast, len = length.value.ast, is_loose = true} if length != nil else value
}

// The one that the types of the arguments fit best, and how many others are just as good
meaning_for :: proc(node: ^Ast_Node, args: []Value) -> (best: ^Pred, others: int, ok: bool) {
	if len(node.meanings) == 1 do return node.meanings[0], 0, true
	best_points := -1
	for pred in node.meanings {
		points := 0
		keep_type_names()
		if pred.is_polymorphic {
			verifier.type_names = match_types(pred, args)
			if !are_known(pred) || !(holds_where(pred) or_else true) do continue
			points = -1
		}
		for arg, i in args do if name := pred.types[i]; arg.type == nil do continue // nobody knows, so it says nothing
		else if name.name != "" {
			type := named_type(pred.place, name, allow_slice = name.is_procedure || !pred.recursive) or_return
			if _, fits := coerce_argument(arg, type); !fits {
				points = min(int)
				break
			}
			points += 1
		}
		if points > best_points do best, best_points, others = pred, points, 0
		else if points == best_points do others += 1
	}
	return best, others, true
}

evaluate_overloaded :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	args: [dynamic]Value
	for arg, i in node.children do append(&args, evaluate_argument(arg, i, node.meanings, scope) or_return)
	if len(node.meanings) == 1 do return evaluate_pred(node, node.meanings[0], args[:], scope)
	best, others := meaning_for(node, args[:]) or_return
	if best == nil do clause_error(node, "there is a '%s', but not for these types", node.text)
	else if others > 0 do clause_error(node, "'%s' can be the one from %s or another one with the same types", node.text, place(best.place.line))
	else do return evaluate_pred(node, best, args[:], scope)
	return
}

coerce_argument :: proc(value: Value, type: ^Type) -> (result: Value, ok: bool) {
	if type.kind == .Procedure do return value, value.type == type
	// Only a contextual integer can take a narrower parameter type.
	// A known value such as int(1) retains its declared type.
	if type.kind == .Sized && value.kind == .Int && fixed_number_type(value) != nil do return {}, false
	if type.kind == .Slice && value.kind == .Map && value.element == type.element do return value, true
	return coerce(value, type)
}

text_of_type_name :: proc(type: Type_Name) -> string {
	if type.is_pointer && type.name == LIST do return fmt.aprintf("[]%s", text_of_type_name(type.arguments[0]))
	length := fmt.tprintf("[%s]", type.length.text) if type.length != nil else ""
	name := fmt.aprintf("%s%s%s%s%s", "[]" if type.is_slice || type.is_elements else fmt.tprintf("map[%s]", text_of_type_name(type.key^) if type.key != nil else "int") if type.is_map else "[?]" if type.is_counted else "", length, "^" if type.is_pointer else "", "$" if type.is_polymorphic else "", type.name)
	for argument, i in type.arguments do if !type.is_procedure do name = fmt.aprintf("%s%s%s", name, "(" if i == 0 else ", ", text_of_type_name(argument))
	return name if len(type.arguments) == 0 || type.is_procedure else fmt.aprintf("%s)", name)
}

wrong_type :: proc(node: ^Ast_Node, i: int, pred: ^Pred, arg: Value) -> (ok: bool) {
	type := pred.types[i]
	given := type.name if type.is_polymorphic else type.inside.name if type.inside != nil && type.inside.is_polymorphic else type.name
	what := ""
	if known := verifier.type_names[given]; known != nil && slice.contains(names_in(pred), given) do what = fmt.tprintf(" and %s is %s", given, text_of_type(known))
	return clause_error(node, "parameter %d of '%s' has to be '%s: %s'%s, but '%s' is '%s'", i + 1, pred.name, pred.params[i], text_of_type_name(type), what, text_of_node(node.children[i]), text_of_type(arg.type) if arg.type != nil && arg.kind != .Nil else "nil")
}

match_types :: proc(pred: ^Pred, args: []Value) -> (names: map[string]^Type) {
	match :: proc(wanted: Type_Name, type: ^Type, names: ^map[string]^Type, is_argument := false) {
		type := type
		if type == nil do return
		if wanted.specialization != nil do match(wanted.specialization^, type, names, is_argument)
		if wanted.counted_by != "" && type.kind == .Array && wanted.counted_by not_in names do names[wanted.counted_by] = type_of_number(type.length)
		if wanted.is_map && is_map_type(type) {
			type = type.record.fields[BELONGS].type
			if wanted.key != nil do match(wanted.key^, key_of(type), names, true)
		}
		if wanted.is_slice || wanted.is_map || wanted.is_elements || wanted.length != nil || wanted.counted_by != "" do type = type.element
		if wanted.is_pointer && type != nil do type = type_behind(type) if type.kind == .Pointer else nil
		if wanted.inside != nil && type != nil {
			match(wanted.inside^, type, names)
			return
		}
		if type == nil || type.kind == .Nil || type.kind == .Member || type.kind == .Literal do return
		// In proc(a, b: $T) -> bool the callback can be the only source of T.
		// The parser keeps the result after the parameter types.
		if wanted.is_procedure {
			if type.kind != .Procedure || type.element == nil || len(wanted.arguments) != len(type.params)+1 do return
			for param, i in type.params do match(wanted.arguments[i], param, names, true)
			match(wanted.arguments[len(type.params)], type.element, names, true)
			return
		}
		if wanted.is_polymorphic && wanted.name not_in names do names[wanted.name] = type if type.kind != .Int || is_argument else type_int
		if type.record != nil && type.kind != .Pointer && len(type.record.arguments) == len(wanted.arguments) do for argument, i in wanted.arguments do match(argument, type.record.arguments[i], names, true)
	}
	for arg, i in args do if pred.types[i].is_constant {
		if type, is_type := arg.special.(^Type); is_type do names[pred.params[i]] = type
		else if number, is_number := known_number(arg.ast); is_number do names[pred.params[i]] = type_of_number(int(number))
	}
	// The first one decides, as in Odin, and 3 fits any type of number.
	for is_untyped in ([2]bool{false, true}) do for arg, i in args do if arg.is_untyped == is_untyped do match(pred.types[i], arg.type, &names)
	for name, type in verifier.type_names do if name not_in names do names[name] = type
	return
}

names_in :: proc(pred: ^Pred) -> []string {
	add :: proc(names: ^[dynamic]string, type: Type_Name) {
		if type.is_polymorphic do add_once(names, type.name)
		if type.counted_by != "" do add_once(names, type.counted_by)
		for argument in type.arguments do add(names, argument)
		for other in ([3]^Type_Name{type.inside, type.key, type.specialization}) do if other != nil do add(names, other^)
	}
	names: [dynamic]string
	for type, i in pred.types {
		if type.is_constant do append(&names, pred.params[i])
		add(&names, type)
	}
	return names[:]
}

are_known :: proc(pred: ^Pred) -> bool { for name in names_in(pred) do if name not_in verifier.type_names do return false; return true }

// A recursive pred about a parameter or a procedure with a name is a pred of its own. Any other one, like o.less, goes through as an argument.
fixed_procedure :: proc(value: Value) -> Value {
	for param in verifier.entry do if param.value.ast == value.ast do return value
	known := known_value(value)
	return value if known != nil && len(known.places) == known.given else {type = value.type}
}

is_fixed_procedure :: proc(pred: ^Pred, i: int) -> bool { return pred.param_types[i].kind == .Procedure && pred.procedures[i].ast != nil }

// A pred with a $T is a different one for every T, as in Odin, and a recursive one for every procedure that it gets.
instance_of_pred :: proc(pred: ^Pred, names: map[string]^Type, args: []Value) -> ^Pred {
	mine := names_in(pred)
	search: for instance in pred.instances {
		for name in mine do if instance.type_names[name] != names[name] do continue search
		for known, i in instance.procedures do if known.type != nil && (known.type != args[i].type || known.ast != fixed_procedure(args[i]).ast) do continue search
		return instance
	}
	group := pred.group[:] if pred.recursive else {pred}
	first := len(verifier.preds)
	for member in group {
		instance := new_clone(member^)
		instance.original, instance.is_polymorphic, instance.instances = member, false, nil
		instance.type_names, instance.group = nil, nil
		instance.procedures = make([]Value, len(member.params))
		for type, i in member.types do if type.is_procedure do for arg, j in args do if arg.kind == .Procedure && pred.params[j] == member.params[i] do instance.procedures[i] = fixed_procedure(arg)
		for name, type in names do instance.type_names[name] = type
		append(&member.instances, instance)
		append(&verifier.preds, instance)
	}
	instances := slice.clone(verifier.preds[first:])
	for instance in instances do if instance.recursive do append(&instance.group, ..instances)
	for instance in instances do if instance.original == pred do return instance
	return pred
}

types_for_lemma :: proc(lemma: ^Pred) -> (are_there: bool) {
	if !lemma.is_polymorphic || are_known(lemma) do return true
	names := names_in(lemma)
	search: for pred in verifier.preds do if pred.original != nil {
		for name in names do if name not_in pred.type_names do continue search
		verifier.type_names = pred.type_names
		return true
	}
	return false
}

length_name :: proc(slice: string) -> string { return fmt.aprintf("len(%s)", slice) }

uses_pred :: proc(node: ^Ast_Node, pred: ^Pred) -> bool {
	return is_call(node) && slice.contains(node.meanings, pred if pred.original == nil else pred.original)
}

// With an int for 'a: Zahl' the body still calculates with exact numbers, as it says.
is_exact_type :: proc(name: Type_Name) -> bool { return (name.name == "Zahl" || name.name == "Nat") && is_just_a_name(name) }

as_exact :: proc(value: Value) -> Value {
	exact := value
	if value.kind == .Int do exact.unbounded = true
	return exact
}

// is_term(e) in the body of is_sum(e): that is about the same, but it's only so many preds until something has to get smaller. So opening it
// comes to an end too.
is_lower :: proc(node: ^Ast_Node, pred, user: ^Pred) -> bool {
	if pred.decreases == nil || user.decreases == nil || len(pred.decreases.children) < 2 || len(user.decreases.children) < 2 do return false
	new, old := last(pred.decreases), last(user.decreases)
	if new.type != .Int || old.type != .Int || (strconv.parse_int(new.text) or_else 0) >= (strconv.parse_int(old.text) or_else 0) do return false
	for argument in node.children do if argument.type != .Ident || !slice.contains(user.params[:], argument.text) do return false
	return true
}

// In 'l + 1 >= u || is_sorted(a, l + 1, u)' l + 1 is below another int, so it is one too, and nothing about it can overflow.
is_an_int_here :: proc(value: Value, scope: ^Scope) -> bool {
	if scope.known == nil || verifier.is_small do return false
	bounds := Bounds{has_differences = true}
	for binding in scope.env do if binding.value.type != nil && binding.value.kind == .Int && !is_number(binding.value.ast) do bounds.known[binding.value.ast] = interval_of(binding.value)
	known := conjuncts(scope.known)
	for _ in 0..<2 do for part in known do learn(&bounds, part)
	return is_inside(bounded(&bounds, value.ast).interval, limits_of(type_int))
}

evaluate_pred :: proc(node: ^Ast_Node, pred: ^Pred, args: []Value, scope: ^Scope) -> (value: Value, ok: bool) {
	pred, args := pred, args
	keep_type_names()
	if len(args) + len(pred.lengths) + len(pred.columns) == len(pred.params) do for i in pred.lengths {
		length := length_of(args[i], learned_from(scope.known))
		if known := lookup(scope.env, length_name(node.children[i].text)); length == nil && known != nil do length = known.value.ast
		if length == nil do return {}, clause_error(node, "'%s' is a list, and '%s' is about a slice of the code" if is_list(args[i].type) || args[i].kind == .Literal else "the length of '%s' isn't known here, and '%s' needs it", text_of_node(node.children[i]), pred.name)
		args = slice.concatenate([][]Value{args, {int_value(length)}})
	}
	for name in pred.columns {
		column := find_ghost(scope.env, name)
		if column == nil do return {}, clause_error(node, "'%s' is about the heap, and here is none", pred.name)
		args = slice.concatenate([][]Value{args, {column.value}})
	}
	if pred.is_polymorphic {
		names := match_types(pred, args)
		verifier.type_names = names
		for type, i in pred.types do if type.is_constant && pred.params[i] not_in names do return {}, clause_error(node, "'%s' of '%s' has to be %s", pred.params[i], pred.name, "a type" if type.name == "typeid" else "a constant")
		if !are_known(pred) do return {}, clause_error(node, "it isn't known what the types of '%s' are here", pred.name)
		holds, is_understood := holds_where(pred)
		if !is_understood do return {}, clause_error(pred.place, "the 'where' of '%s' isn't understood", pred.name)
		if !holds do return {}, clause_error(node, "'%s' isn't for these types: %s", pred.name, pred.where_text)
		pred = instance_of_pred(pred, names, args)
	}
	if pred.declaration == nil && pred.body == nil do declare_unknown(pred) or_return
	if pred.recursive && pred.declaration == nil do declare_recursive(node, pred) or_return
	if pred.failed {
		if pred.why_failed.text != "" do not_verified(pred.why_failed.line, "%s", pred.why_failed.text)
		return
	}
	params: [dynamic]Binding
	for arg, i in args {
		arg := with_its_length(arg, node.children[i], scope) if i < len(node.children) && !pred.recursive else arg
		param := arg
		if name := pred.types[i]; name.name != "" {
			wanted := named_type(pred.place, name, allow_slice = name.is_procedure || !pred.recursive) or_return
			matches: bool
			if wanted == type_int && arg.kind == .Int && arg.unbounded && is_an_int_here(arg, scope) do arg.unbounded = false
			param, matches = coerce_argument(arg, wanted)
			if !matches && name.is_procedure {
				return {}, clause_error(node, "parameter %d of '%s' needs %s, got %s", i + 1, pred.name, text_of_type(wanted), kind_of(arg))
			}
			if !matches do return {}, wrong_type(node, i, pred, arg)
			if is_exact_type(name) do param = as_exact(param)
		}
		append(&params, Binding{name = pred.params[i], value = param})
	}
	if pred.recursive || pred.body == nil {
		args := make([]Term, len(params))
		for param, i in params {
			converted, matches := coerce(param.value, pred.param_types[i])
			if !matches do return {}, wrong_type(node, i, pred, param.value)
			args[i] = converted.ast
		}
		declaration := pred.declaration
		inside := pred.recursive && scope.pred != nil && slice.contains(pred.group[:], scope.pred)
		if pred.recursive do declaration = pred.closed_declaration if inside && !is_lower(node, pred, scope.pred) || scope.closed else pred.open_declaration
		value = {type = pred.result_type, ast = apply(declaration, ..args[:]), unbounded = pred.result_range != .Int}
		append(&verifier.applied, value.ast)
		// In its own definition it is only used if the pointer isn't nil or the number is smaller and not negative, so that it comes to an
		// end.
		if !inside do return value, true
		if pred.is_set {
			if scope.steps == false_formula do return bool_value(false_formula), true
			if scope.steps != nil do value.ast = and(value.ast, less(apply(pred.steps, ..args), scope.steps))
			return value, true
		}
		if goes_on := pred_gets_smaller(node, pred, params[:], scope) or_return; goes_on != nil {
			if value.kind == .Bool do value.ast = and(goes_on, value.ast)
			else {
				other := int_const(0) if value.kind == .Int else fresh_constant("nothing", sort_of(value.type))
				value.ast = if_then_else(goes_on, value.ast, other)
			}
		}
		return value, true
	}
	value = hidden_pred(pred, params[:], scope) or_return
	if value.type != nil do return as_result(value, pred, node)
	type := named_type(pred.place, pred.result, allow_slice = true) or_return if pred.result.name != "" else nil
	if len(verifier.heap_columns) > 0 do for c in verifier.heap_columns {
		if column := find_ghost(scope.env, c.name); column != nil do append(&params, column^)
	}
	inner := Scope{theorem = scope.theorem, env = params[:], pred = pred, closed = scope.closed, outer = scope, known = scope.known}
	if !has_only_values(type) do inner.body, inner.body_type = pred.body, type
	value, ok = evaluate_node(pred.body, &inner)
	if ok do return as_result(value, pred, node)
	if verifier.defining == nil && !verifier.is_quiet do detail("in the pred '%s'", pred.name)
	return
}

has_only_values :: proc(type: ^Type) -> bool { return type == nil || type.kind == .Int || type.kind == .Sized || type.kind == .Real || type.kind == .Bool }

// What a pred gives has the type that it is declared with: a '-> int' overflows as in Odin, a '-> Zahl' never does.
as_result :: proc(value: Value, pred: ^Pred, node: ^Ast_Node) -> (result: Value, ok: bool) {
	type := named_type(pred.place, pred.result, allow_slice = true) or_return if pred.result.name != "" else nil
	is_number := value.type != nil && (value.kind == .Int || value.kind == .Sized)
	switch {
	case type == nil || type.kind == .Bool: return value, true // without a type it is only known what most preds are
	case is_number && type.kind == .Int && type.range != .Int: return to_zahl(value), true
	case is_number && (type.kind == .Int || type.kind == .Sized): result, ok = convert_number(value, type)
	case: result, ok = coerce(value, type)
	}
	if !ok do clause_error(node, "this can't be the result of the pred '%s'", pred.name)
	return
}

Compared :: struct { less, same: Term }

// A part of a tree is smaller than the tree, if on the way there everything is what it is read as. After 'case ^Sum' the union that is made
// out of it again is the same one.
compare_sizes :: proc(new, old: Value) -> (step: Compared, ok: bool) {
	if new.type == nil || old.type == nil do return
	if new.kind == .Int && old.kind == .Int do return {and(at_most(int_const(0), new.ast), less(new.ast, old.ast)), equal(new.ast, old.ast)}, true
	if is_operation(new.ast, z3.OP_ITE) {
		condition := argument(new.ast, 0)
		a := compare_sizes({type = new.type, ast = argument(new.ast, 1)}, old) or_return
		b := compare_sizes({type = new.type, ast = argument(new.ast, 2)}, old) or_return
		return {if_then_else(condition, a.less, b.less), if_then_else(condition, a.same, b.same)}, true
	}
	same, part := true_formula, new.ast
	search: for part != old.ast {
		for record in verifier.records_in_order do for maker, i in record.makers do if is_app_of(part, maker) && is_app_of(argument(part, 0), record.getters[i]) {
			part = argument(argument(part, 0), 0)
			same = and(same, apply(record.testers[i], part))
			continue search
		}
		break
	}
	if part == old.ast do return {false_formula, same}, true
	when_ := part_of(part, old.ast) or_return
	return {and(same, when_), false_formula}, true
}

// What has to be smaller each time: what is after 'decreases', or the pointer that was found
measure_of :: proc(pred: ^Pred) -> []^Ast_Node {
	if pred.decreases != nil do return pred.decreases.children[:]
	only := make([]^Ast_Node, 1)
	only[0] = make_node(.Ident, pred.place.line, pred.params[pred.shrinking])
	return only
}

// The first thing that isn't the same has to be smaller, and if all are the same then there have to be fewer of them. Nil if it always is.
pred_gets_smaller :: proc(node: ^Ast_Node, pred: ^Pred, params: []Binding, scope: ^Scope) -> (smaller: Term, ok: bool) {
	outer := Scope{theorem = scope.theorem, env = scope.env, known = scope.known}
	inner := Scope{theorem = scope.theorem, env = params, known = scope.known}
	olds, news := measure_of(scope.pred), measure_of(pred)
	steps: [dynamic]Compared
	for old, i in olds do if i < len(news) {
		step, comparable := compare_sizes(evaluate_node(news[i], &inner) or_return, evaluate_node(old, &outer) or_return)
		if !comparable {
			new := text_of_node(news[i]) if pred.decreases != nil else pred.params[pred.shrinking]
			return {}, clause_error(node, "here '%s' has to be '%s' or a part of it, like %s, so that it gets smaller", new, text_of_node(old), "x.next, x[1:] or x[0]")
		}
		append(&steps, step)
		if step.same == false_formula do break
	}
	always_differ := len(steps) > 0 && steps[len(steps)-1].same == false_formula
	smaller = false_formula if always_differ || len(news) >= len(olds) else true_formula
	if !always_differ || len(steps) > 1 do for member in pred.group do member.can_stay = true
	#reverse for step in steps do smaller = or(step.less, and(step.same, smaller))
	left := true_formula
	known := conjuncts(scope.known if scope.known != nil else true_formula)
	for part in conjuncts(smaller) do if !slice.contains(known[:], part) do left = and(left, part)
	if left != true_formula && len(steps) > 1 && quick_check(and(scope.known, not(left)) if scope.known != nil else not(left), nil, 50) == .L_FALSE do left = true_formula
	return nil if left == true_formula else left, true
}

// Preds that use each other for a slice or a string: its length gets smaller, or it stays the same and that can only happen a few times.
guess_for_group :: proc(group: []^Pred) {
	Search :: struct { group: []^Pred, sizes: []int, ranks: []int }
	rank :: proc(search: ^Search, position: int, depth: int) -> (ok: bool) {
		pred := search.group[position]
		if depth > len(search.group) do return false
		for node in nodes_in(pred.body) do if is_call(node) do for used in node.meanings {
			at := slice.linear_search(search.group, used) or_continue
			argument := node.children[search.sizes[at]]
			if argument.type == .Part do continue
			if argument.type != .Ident || argument.text != pred.params[search.sizes[position]] do return false
			rank(search, at, depth + 1) or_return
			search.ranks[position] = max(search.ranks[position], search.ranks[at] + 1)
		}
		return true
	}
	search := Search{group, make([]int, len(group)), make([]int, len(group))}
	for pred, i in group {
		if pred.decreases != nil || pred.body == nil do return
		search.sizes[i] = -1
		#reverse for type, j in pred.types do if type.is_slice || type.name == "string" && is_just_a_name(type) do search.sizes[i] = j
		if search.sizes[i] < 0 do return
	}
	for _, i in group do if !rank(&search, i, 0) do return
	for pred, i in group {
		line := pred.place.line
		pred.decreases = make_node(.List, line, "decreases", make_node(.Func, line, "len", make_node(.Ident, line, pred.params[search.sizes[i]])), make_node(.Int, line, fmt.aprintf("%d", search.ranks[i])))
	}
}

guess_decreases :: proc(pred: ^Pred) {
	Search :: struct {
		pred: ^Pred,
		position, goes_down, goes_up, others: int,
		limit: ^Ast_Node,
	}
	look_at :: proc(search: ^Search, node: ^Ast_Node) {
		param := search.pred.params[search.position]
		is_param :: proc(node: ^Ast_Node, name: string) -> bool { return node.type == .Ident && node.id == .None && node.text == name }
		if is_call(node) && slice.contains(node.meanings, search.pred) {
			argument := node.children[search.position]
			amount: ^Ast_Node
			if len(argument.children) == 2 && is_param(argument.children[0], param) do amount = last(argument)
			#partial switch argument.id if amount != nil && amount.type == .Int && amount.text != "0" else .None {
			case .Minus:  search.goes_down += 1
			case .Plus:   search.goes_up += 1
			case .Divide: if amount.text != "1" do search.goes_down += 1; else do search.others += 1
			case: if argument.id == .Modulo && is_param(last(argument), param) do search.goes_down += 1; else do search.others += 1
			}
		}
		#partial switch node.id {
		case .Eq, .Neq, .Geq, .Gtr, .Leq, .Less: if search.limit == nil {
			for pair in ([2][2]^Ast_Node{{first(node), last(node)}, {last(node), first(node)}}) {
				side := pair[0]
				if (side.id == .Plus || side.id == .Minus) && len(side.children) == 2 && last(side).type == .Int do side = first(side) // l + 1 >= u
				if is_param(side, param) && only_has_params(pair[1], search.pred, param) do search.limit = pair[1]
			}
		}
		}
		for child in node.children do look_at(search, child)
	}
	only_has_params :: proc(node: ^Ast_Node, pred: ^Pred, but: string) -> bool {
		if node.type == .Ident && (!slice.contains(pred.params[:], node.text) || node.text == but) do return false
		for child in node.children do if !only_has_params(child, pred, but) do return false
		return true
	}
	if pred.decreases != nil || pred.body == nil do return
	for type, i in pred.types do if type.is_pointer && (type.name != LIST || shrinks(pred.body, pred, i)) do return
	for i in 0..<len(pred.params) {
		search := Search{pred = pred, position = i}
		look_at(&search, pred.body)
		if search.others > 0 || search.goes_down > 0 && search.goes_up > 0 || search.goes_down + search.goes_up == 0 || search.goes_up > 0 && search.limit == nil do continue
		measure := make_node(.Ident, pred.place.line, pred.params[i])
		if search.goes_up > 0 do measure = join_nodes(.Minus, search.limit, measure)
		pred.decreases = make_node(.List, pred.place.line, "decreases", measure)
		return
	}
}

// f(s[1:]), or f(a[1:], b) and f(a, b[1:]): their lengths together
guess_lengths :: proc(pred: ^Pred) {
	if pred.decreases != nil || pred.body == nil do return
	is_part := make([]bool, len(pred.params))
	is_same :: proc(argument: ^Ast_Node, name: string) -> bool { return argument.type == .Ident && argument.text == name }
	calls: [dynamic]^Ast_Node
	for node in nodes_in(pred.body) do if is_call(node) && slice.contains(node.meanings, pred) {
		append(&calls, node)
		for argument, i in node.children do is_part[i] ||= argument.type == .Part && is_same(first(argument), pred.params[i]) && pred.types[i].name != LIST
	}
	length: ^Ast_Node
	for is_one, i in is_part do if is_one {
		one := make_node(.Func, pred.place.line, "len", make_node(.Ident, pred.place.line, pred.params[i]))
		length = one if length == nil else join_nodes(.Plus, length, one)
	}
	for call in calls {
		has_part := false
		for argument, i in call.children do if is_part[i] && !is_same(argument, pred.params[i]) {
			if argument.type != .Part || !is_same(first(argument), pred.params[i]) do return
			has_part = true
		}
		if !has_part do return
	}
	if length != nil do pred.decreases = make_node(.List, pred.place.line, "decreases", length)
}

read_pred_types :: proc(pred: ^Pred) -> (sorts: []^z3.Sort, ok: bool) {
	pred.param_types = make([]^Type, len(pred.params))
	sorts = make([]^z3.Sort, len(pred.params))
	for name, i in pred.types {
		if name.is_procedure {
			if len(pred.procedures) > 0 && pred.procedures[i].type != nil do pred.param_types[i] = pred.procedures[i].type
			else do pred.param_types[i] = named_type(pred.place, name, allow_slice = true) or_return
		} else if type := type_of_column(pred.params[i]); type != nil do pred.param_types[i] = type
		else do pred.param_types[i] = named_type(pred.place, name) or_return
		sorts[i] = sort_of(pred.param_types[i])
	}
	pred.result_type = named_type(pred.place, pred.result) or_return
	pred.is_natural = pred.result_type.range == .Nat && pred.result_type.kind == .Int || pred.recursive && pred.body != nil && !ieee_float(pred.result_type) && (pred.result_type.kind == .Real || pred.result_type.kind == .Int)
	pred.result_range = pred.result_type.range
	if pred.result_type.kind == .Int do pred.result_type = type_int
	return sorts, true
}

name_for_z3 :: proc(pred: ^Pred) -> string {
	same := 0
	for other in verifier.preds {
		if other == pred do break
		same += int(other.name == pred.name)
	}
	return pred.name if same == 0 else fmt.tprintf("%s!%d", pred.name, same)
}

declare_unknown :: proc(pred: ^Pred) -> (ok: bool) {
	pred.failed = true
	sorts := read_pred_types(pred) or_return
	pred.failed = false
	pred.declaration = function(name_for_z3(pred), sorts[:], sort_of(pred.result_type))
	if pred.is_natural do append(&verifier.definitions_of_preds, always_natural(pred, pred.declaration))
	if pred.is_an_int = gives_int(pred); pred.is_an_int do append(&verifier.definitions_of_preds, is_always_an_int(pred, pred.declaration))
	return true
}

// A definition that doesn't come to an end can be a contradiction, like f(x) = f(x) + 1. So one of the pointers has to be replaced by one
// of its own fields wherever the pred uses itself, or it goes by what is after 'decreases'.
declare_recursive :: proc(node: ^Ast_Node, pred: ^Pred) -> (ok: bool) {
	was_guarded := verifier.is_guarded
	verifier.is_guarded = false
	defer verifier.is_guarded = was_guarded
	for member in pred.group do member.failed = true
	defer if !ok {
		for member in pred.group do member.why_failed = verifier.last_failure
		if verifier.defining == nil && !verifier.is_quiet do detail("in the pred '%s'", pred.name)
	}
	for member in pred.group {
		sorts := read_pred_types(member) or_return
		member.shrinking = 0 if member.is_set else -1
		if member.decreases != nil {
			env := make([]Binding, len(member.params))
			for name, i in member.params do if member.param_types[i].kind != .Procedure do env[i] = {name = name, value = variable_value(member.param_types[i], fresh_constant(name, sort_of(member.param_types[i]))), ghost_type = type_of_column(name)}
			scope := Scope{theorem = new(Theorem), env = env}
			for part in member.decreases.children {
				value := evaluate_node(part, &scope) or_return
				position := lookup_position(env, part.text) if part.type == .Ident else -1
				if value.kind != .Int && (!is_inductive(value.type) || position < 0) do return clause_error(part, "a pred that calls itself can only count down over int, a pointer or a union of them, and '%s' is %s: what it descends on has to be an int or a Nat", part.text, text_of_type(value.type))
				if position >= 0 && (member.shrinking < 0 || is_inductive(value.type) && member.param_types[member.shrinking].kind == .Int) do member.shrinking = position
			}
			member.shrinking = max(member.shrinking, 0)
		} else if len(member.group) == 1 {
			for type, i in member.param_types do if is_inductive(type) && shrinks(member.body, member, i) do member.shrinking = i
		} else do #reverse for type, i in member.param_types do if is_inductive(type) do member.shrinking = i
		if member.shrinking < 0 && !member.is_opaque do return clause_error(member.place, "'%s' uses itself, but nothing gets smaller: use it with a field of one of its pointers, like %s(list.next), or add a 'decreases'", member.name, member.name)
		name := symbol(name_for_z3(member))
		result_sort := sort_of(member.result_type)
		member.declaration = z3.mk_rec_func_decl(z3_context, name, u32(len(sorts)), raw_data(sorts), result_sort)
		member.open_declaration = function(fmt.tprintf("%s!open", name_for_z3(member)), sorts[:], result_sort)
		member.closed_declaration = function(fmt.tprintf("%s!closed", name_for_z3(member)), sorts[:], result_sort)
		if member.is_set {
			member.declaration = function(fmt.tprintf("%s!any", name_for_z3(member)), sorts[:], result_sort)
			member.steps = function(fmt.tprintf("%s!steps", name_for_z3(member)), sorts[:], int_sort)
			verifier.has_sets = true
		}
		append(&verifier.replaced, member.open_declaration, member.closed_declaration)
		for _ in 0..<2 do append(&verifier.replacements, apply(member.declaration, ..places_of(member.param_types)))
	}
	depth := len(verifier.applied)
	defer resize(&verifier.applied, depth)
	bodies: [dynamic]Term
	all_args: [dynamic][]Term
	for member in pred.group do member.failed = false
	for member in pred.group do verifier.has_quantified ||= has_quantifier(member.body)
	for member in pred.group {
		env := make([]Binding, len(member.params))
		args := make([]Term, len(member.params))
		for name, i in member.params {
			args[i] = fresh_constant(name, sort_of(member.param_types[i]))
			env[i] = {name = name, value = variable_value(member.param_types[i], args[i]) if !is_fixed_procedure(member, i) else member.procedures[i], ghost_type = type_of_column(name)}
		}
		scope := Scope{theorem = new(Theorem), env = env, pred = member}
		if !has_only_values(member.result_type) do scope.body, scope.body_type = member.body, member.result_type
		if member.is_set {
			if !is_growing(member, member.body, true) || !declare_set(member, args, &scope) do return false
			continue
		}
		body, body_ok := evaluate_node(member.body, &scope)
		if body_ok do body, body_ok = as_result(body, member, member.body)
		if !body_ok {
			for other in pred.group do other.failed = true
			return false
		}
		define_recursive(member.declaration, args, with_exact_strings(revealed(with_real_functions(body.ast))))
		define_once(member, args, body.ast)
		member.opened = {args, body.ast}
		append(&bodies, body.ast)
		append(&all_args, args)
		find_frames(member)
	}
	if pred.is_set {
		if pred.visits != nil && !pred.visits.failed && len(pred.group) == 1 && (pred.visits.declaration != nil || declare_recursive(pred.place, pred.visits)) {
			between, always := same_in_both_heaps(pred)
			append(&verifier.definitions_of_preds, ..always[:])
			append(&verifier.facts_about_heaps, Facts_About_Heaps{pred, between[:]})
		}
		return true
	}
	defer add_laws_of_lists(node, pred)
	prove_limits(pred.group[:], bodies[:], all_args[:])
	if !prove_natural(pred.group[:], bodies[:], all_args[:], false) {
		only_hoped := false
		for member in pred.group do if member.is_natural && member.result.name != "Nat" do member.is_natural, only_hoped = false, true
		if !only_hoped || !prove_natural(pred.group[:], bodies[:], all_args[:], false) do prove_natural(pred.group[:], bodies[:], all_args[:], true)
	}
	if len(pred.group) == 1 && pred.group[0].recursive && pred.group[0].result_type.kind == .Int && len(pred.columns) == 0 do find_what_a_change_does(pred.group[0], all_args[0], bodies[0])
	for member, i in pred.group do if member.result_type.kind == .Real && !ieee_float(member.result_type) || member.recursive && member.is_natural {
		member.parameters, member.formula = all_args[i], bodies[i]
		compare_with_others(member)
		if member.result_type.kind == .Int do find_what_grows(member)
	}
	return true
}

// Sums are often compared, like the sum of all x with the one of all |x|, so these inductions are done here: is |f(a, n)| < g(n) for all of
// the parameters, or <=? g has the same parameters or some of them. The first parameters for which it's wrong would have f and g inside of
// the bodies with others for which it's right, or that are never looked at, and for these it can be what one likes, because g is never
// negative.
compare_with_others :: proc(pred: ^Pred) {
	MOST_OTHERS :: 8
	is_smaller :: proc(f, g: Term, is_strict: bool) -> Term {
		if is_strict do return and(real_less(f, g), real_less(negated(f), g))
		return and(real_at_most(f, g), real_at_most(negated(f), g))
	}
	arguments_of :: proc(args: []Term, positions: []int) -> []Term {
		some := make([]Term, len(positions))
		for &arg, i in some do arg = args[positions[i]]
		return some
	}
	is_always_smaller :: proc(f, g: ^Pred, a, b: ^z3.Func_Decl, positions: []int, needs_both, is_strict: bool) -> Term {
		args := unknowns(f.param_types)
		some := arguments_of(args, positions)
		x, y := apply(a, ..args), apply(b, ..some)
		return for_all(args, {pattern(x, y) if needs_both else pattern(x)}, implies(and(naturals_of(f, args), naturals_of(g, some)), is_smaller(x, y, is_strict)))
	}
	is_provably_smaller :: proc(f, g: ^Pred, is_strict: bool) -> (positions: []int, ok: bool) {
		if !g.is_natural || len(g.parameters) == 0 || len(f.parameters) < len(g.parameters) || f.result_type.kind != g.result_type.kind do return
		chosen: [dynamic]int
		for arg in g.parameters {
			start := chosen[len(chosen)-1] + 1 if len(chosen) > 0 else 0
			for other, i in f.parameters[start:] do if sort_in(arg) == sort_in(other) {
				append(&chosen, start + i)
				break
			}
		}
		if len(chosen) != len(g.parameters) do return
		some := arguments_of(f.parameters, chosen[:])
		other := z3.substitute(z3_context, g.formula, u32(len(some)), raw_data(g.parameters), raw_data(some))
		is_wrong := and(and(naturals_of(f, f.parameters), naturals_of(g, some)), not(is_smaller(f.formula, other, is_strict)))
		return chosen[:], quick_check(is_wrong, is_always_smaller(f, g, f.closed_declaration, g.closed_declaration, chosen[:], false, is_strict), 50) == .L_FALSE
	}
	count := 0
	for other in verifier.preds do if other != pred && !other.failed && other.formula != nil && !slice.contains(pred.group[:], other) {
		if count += 1; count > MOST_OTHERS do return
		for pair in ([2][2]^Pred{{pred, other}, {other, pred}}) do for is_strict in ([2]bool{true, false}) {
			f, g := pair[0], pair[1]
			positions := is_provably_smaller(f, g, is_strict) or_continue
			for version in 0..<2 do append(&verifier.definitions_of_preds, is_always_smaller(f, g, versions_of(f)[version], versions_of(g)[version], positions, true, is_strict))
			break
		}
	}
}

// If f(a, n - 1) <= f(a, n) for all a and n then f(a, i) <= f(a, j) for all i <= j.
find_what_grows :: proc(pred: ^Pred) {
	grows_with: [dynamic]int
	others: map[^z3.Func_Decl]bool
	for other in verifier.preds do if other.recursive do for declaration in versions_of(other) do others[declaration] = true
	for type, position in pred.param_types do if type.kind == .Int {
		with :: proc(args: []Term, position: int, value: Term) -> []Term {
			args := slice.clone(args)
			args[position] = value
			return args
		}
		n := pred.parameters[position]
		less_by_one := sub(n, int_const(1))
		before := apply(pred.closed_declaration, ..with(pred.parameters, position, less_by_one))
		its_body := replaced(pred.formula, {n}, {less_by_one})
		natural := and(naturals_of(pred, pred.parameters), naturals_of(pred, with(pred.parameters, position, less_by_one)))
		if quick_check(and(natural, not(at_most(before, pred.formula))), equal(before, its_body), 50) != .L_FALSE do continue
		args := unknowns(pred.param_types)
		i, j := args[position], fresh_constant("x", int_sort)
		all := slice.concatenate([][]Term{args, {j}})
		// If it counts something then i < j and p(a[i]) gives count(a, i) < count(a, j).
		is_sum := true
		for term in subterms(pred.formula) do is_sum &&= !is_application(term) || function_of(term) not_in others || term == before
		next := add(i, int_const(1))
		one_more := replaced(replaced(pred.formula, pred.parameters, args), {i}, {next})
		for declaration in versions_of(pred) {
			x, y := apply(declaration, ..args), apply(declaration, ..with(args, position, j))
			says := at_most(x, y)
			if is_sum do says = and(says, implies(and(less(i, j), naturals_of(pred, with(args, position, next))), at_most(one_more, y)))
			append(&verifier.definitions_of_preds, for_all(all, {pattern(x, y)}, implies(and(naturals_of(pred, args), at_most(i, j)), says)))
		}
		append(&grows_with, position)
	}
	pred.grows_with = grows_with[:]
}

quick_check :: proc(formula, fact: Term, milliseconds: u32) -> z3.LBool {
	solver := quick_solver(milliseconds)
	facts: [dynamic]Term
	if fact != nil do append(&facts, fact)
	for limit in verifier.result_limits do if may_rely_on(limit.theorem) do append(&facts, limit.fact)
	for other in verifier.preds do if !other.failed && other.declaration != nil {
		declaration := other.declaration if other.body == nil else other.closed_declaration
		if other.is_natural do append(&facts, always_natural(other, declaration))
		if other.is_an_int do append(&facts, is_always_an_int(other, declaration))
	}
	formula := with_closed_calls(revealed(formula))
	parts := []Term{formula}
	if has_product(formula) {
		definitions := verifier.definitions_of_preds
		verifier.definitions_of_preds = facts
		parts = with_products(formula, is_all_closed = true)
		verifier.definitions_of_preds = definitions
	}
	for limited in verifier.limited_types do append(&facts, limited.fact)
	if verifier.strings.has_length != nil do append(&facts, verifier.strings.has_length)
	for some in ([][]Term{facts[:], facts_about_reals(formula), parts}) do for part in some do z3.solver_assert(z3_context, solver, part)
	return z3.solver_check(z3_context, solver)
}

with_closed_calls :: proc(formula: Term) -> Term {
	from: [dynamic]^z3.Func_Decl
	to: [dynamic]Term
	for pred in verifier.preds do if pred.open_declaration != nil && pred.closed_declaration != nil && len(pred.param_types) > 0 {
		append(&from, pred.open_declaration)
		append(&to, apply(pred.closed_declaration, ..places_of(pred.param_types)))
	}
	return replaced_functions(formula, from[:], to[:])
}

always_natural :: proc(pred: ^Pred, declaration: ^z3.Func_Decl) -> Term {
	args := unknowns(pred.param_types)
	app := apply(declaration, ..args)
	natural := naturals_of(pred, args)
	says := implies(natural, is_not_negative(app)) if pred.only_natural else is_not_negative(app)
	if pred.is_positive do says = and(says, implies(natural, at_most(int_const(1), app)))
	return for_all(args, {pattern(app)}, says) if len(args) > 0 else says
}

gives_int :: proc(pred: ^Pred) -> bool { return pred.result_type.kind == .Int && pred.result_range == .Int }

// The result of a '-> int' is one, wherever its parameters are.
is_always_an_int :: proc(pred: ^Pred, declaration: ^z3.Func_Decl) -> Term {
	args := unknowns(pred.param_types)
	app := apply(declaration, ..args)
	says := implies(are_valid(pred, args), and(fits_type(type_int, app), equal(to_int({type = type_int, ast = app}).ast, app)))
	return for_all(args, {pattern(app)}, says) if len(args) > 0 else says
}

are_valid :: proc(pred: ^Pred, args: []Term) -> Term {
	all := true_formula
	for arg, i in args do all = and(all, fits_type(pred.param_types[i], arg))
	return all
}

prove_limits :: proc(group: []^Pred, bodies: []Term, args: [][]Term) {
	wrong := false_formula
	for member, i in group do if gives_int(member) do wrong = or(wrong, and(are_valid(member, args[i]), not(fits_type(type_int, bodies[i]))))
	if wrong == false_formula do return
	for member in group do member.is_an_int = gives_int(member)
	if quick_check(wrong, nil, 200) == .L_FALSE {
		for member in group do if member.is_an_int do for declaration in versions_of(member) {
			append(&verifier.definitions_of_preds, is_always_an_int(member, declaration))
		}
	} else do for member in group do member.is_an_int = false
}

naturals_of :: proc(pred: ^Pred, args: []Term) -> Term {
	all := true_formula
	for arg, i in args do if pred.param_types[i].kind == .Int && pred.param_types[i].range == .Nat do all = and(all, at_most(int_const(0), arg))
	return all
}

is_not_negative :: proc(a: Term) -> Term {
	return real_at_most(real_zero(), a) if sort_in(a) == real_sort else at_most(int_const(0), a)
}

prove_natural :: proc(group: []^Pred, bodies: []Term, args: [][]Term, only_natural: bool) -> (is_proved: bool) {
	wrong := false_formula
	for member, i in group do if member.is_natural {
		is_wrong := not(is_not_negative(bodies[i]))
		if only_natural do is_wrong = and(is_wrong, naturals_of(member, args[i]))
		wrong = or(wrong, is_wrong)
	}
	if wrong == false_formula do return true
	for member in group do member.only_natural = only_natural
	is_proved = quick_check(wrong, nil, 200) == .L_FALSE
	if !is_proved && !only_natural do return
	if member := group[0]; is_proved && len(group) == 1 && member.result_type.kind == .Int {
		member.is_positive = true
		member.is_positive = quick_check(and(naturals_of(member, args[0]), at_most(bodies[0], int_const(0))), nil, 50) == .L_FALSE
	}
	for member in group do if member.is_natural {
		member.is_natural, member.only_natural = is_proved, only_natural
		if is_proved do for declaration in versions_of(member) {
			append(&verifier.definitions_of_preds, always_natural(member, declaration))
		} else do tell(.Note, member.place.line, "", "it isn't clear that '%s' always is a Nat, so the proofs can't use it", member.name)
	}
	return
}

has_quantifier :: proc(node: ^Ast_Node, depth := 0) -> bool {
	if node.type == .Forall || node.type == .Exists do return true
	if is_call(node) && depth < 10 do for pred in node.meanings {
		if !pred.recursive && pred.body != nil && has_quantifier(pred.body, depth + 1) do return true
	}
	for child in node.children do if has_quantifier(child, depth) do return true
	return false
}

shrinks :: proc(node: ^Ast_Node, pred: ^Pred, position: int) -> bool {
	is_part :: proc(node: ^Ast_Node, names: []string) -> bool {
		#partial switch node.type {
		case .Ident: return slice.contains(names, node.text)
		case .Field, .Behind, .Variant, .Index, .Part: return is_part(first(node), names)
		}
		return false
	}
	search :: proc(node: ^Ast_Node, pred: ^Pred, position: int, names: ^[dynamic]string) -> bool {
		if uses_pred(node, pred) {
			if position >= len(node.children) do return false
			arg := node.children[position]
			if arg.type == .Ident || !is_part(arg, names[:]) do return false
		}
		before := len(names)
		defer resize(names, before)
		if node.type == .Switch && first(node).id == .In && is_part(last(first(node)), names[:]) do append(names, first(node).children[0].text)
		for child in node.children {
			if child.type == .Var && child.text == pred.params[position] do return false
			if !search(child, pred, position, names) do return false
		}
		return true
	}
	names: [dynamic]string
	append(&names, pred.params[position])
	return search(node, pred, position, &names)
}

// A pred without anything that gets smaller is a recursive set: something is in it if that takes a finite number of steps, like a path that
// is an edge after a shorter path. The number of the steps is what an induction about it goes by.
//
//	steps(x) >= 0,  body(set) ==> x in set,  x in set ==> body(the ones in the set with fewer steps than x)
declare_set :: proc(pred: ^Pred, args: []Term, scope: ^Scope) -> (ok: bool) {
	into := evaluate_node(pred.body, scope) or_return
	pred.formula, pred.parameters = into.ast, args
	scope.steps = apply(pred.steps, ..args)
	out := evaluate_node(pred.body, scope) or_return
	if into.kind != .Bool do return clause_error(pred.body, "this can't be the result of the pred '%s'", pred.name)
	open, closed := apply(pred.open_declaration, ..args), apply(pred.closed_declaration, ..args)
	says := and(at_most(int_const(0), scope.steps), and(implies(into.ast, open), implies(open, out.ast)))
	scope.steps = false_formula
	at_once := simplified((evaluate_node(pred.body, scope) or_return).ast)
	// With reaches(a, b) :: a == b || exists c :: step(a, c) && reaches(c, b) one step is enough if c is b. Nobody would think of b, so it
	// also says that reaches(b, b) is true.
	ends := true_formula
	ways: [dynamic]Term
	flatten(at_once, true, &ways)
	for no in ways do if way := argument(no, 0) if is_operation(no, z3.OP_NOT) else no; is_operation(way, z3.OP_EQ) && way != no do for arg in args do for i in 0..<2 {
		if argument(way, i) == arg && !contains(argument(way, 1 - i), arg) do ends = and(ends, replaced(closed, {arg}, {argument(way, 1 - i)}))
	}
	append(&verifier.definitions_of_preds, for_all(args, {pattern(open)}, and(and(equal(open, closed), says), ends)))
	if at_once != false_formula do append(&verifier.definitions_of_preds, for_all(args, {pattern(closed)}, implies(at_once, closed)))
	append(&verifier.quantifiers_in_bodies, for_all(args, {pattern(apply(pred.declaration, ..args))}, with_real_functions(says)))
	return true
}

// On the way down a tree the limits in bst(x, low, high) change in every round, and maybe nobody knows them. So this is the least number of steps
// with any limits, if there are some for which it's true.
least_steps :: proc(pred: ^Pred, args: []Term) -> Term {
	kept :: proc(pred: ^Pred, args: []Term) -> []Term {
		found: [dynamic]Term
		is_node_found := false
		for arg, i in args {
			is_node := i < len(pred.params) - len(pred.columns) && changes_on_the_way(pred, i) && is_into_heap(pred, i) && !is_node_found
			is_node_found ||= is_node
			if is_node || i >= len(pred.params) - len(pred.columns) || !changes_on_the_way(pred, i) do append(&found, arg)
		}
		return found[:]
	}
	if pred.least == nil {
		all := make([]Term, len(args))
		for arg, i in args do all[i] = fresh_constant(pred.params[i], sort_in(arg))
		same := kept(pred, all)
		sorts := make([]^z3.Sort, len(same))
		for term, i in same do sorts[i] = sort_in(term)
		pred.least = function(fmt.tprintf("%s!least", name_for_z3(pred)), sorts, int_sort)
		with_least := slice.clone(all)
		for arg, i in all do if !slice.contains(same, arg) do with_least[i] = apply(function(fmt.tprintf("%s!least!%s", name_for_z3(pred), pred.params[i]), sorts, sort_in(arg)), ..same)
		is_in, least := apply(pred.closed_declaration, ..all), apply(pred.least, ..same)
		is_least := and(apply(pred.closed_declaration, ..with_least), equal(apply(pred.steps, ..with_least), least))
		append(&verifier.definitions_of_preds, for_all(all, {pattern(is_in)}, implies(is_in, and(is_least, at_most(least, apply(pred.steps, ..all))))))
	}
	return apply(pred.least, ..kept(pred, args))
}

// If more is in the set then the body is never false because of that. Without this there may be no such set, like for x in S if x isn't.
is_growing :: proc(pred: ^Pred, node: ^Ast_Node, is_positive: bool) -> (ok: bool) {
	uses_it :: proc(pred: ^Pred, node: ^Ast_Node) -> bool {
		for part in nodes_in(node) do for member in pred.group do if uses_pred(part, member) do return true
		return false
	}
	is_it := false
	for member in pred.group do is_it ||= uses_pred(node, member)
	is_known := is_positive || !is_it
	for child, i in node.children do if uses_it(pred, child) && is_known {
		is_flipped := node.id == .Not || node.id == .Implies && i == 0
		#partial switch node.type {
		case .Forall: for var in variables_of(node) do is_known &&= var.type_name.name == IN_RANGE
		case .Exists:
		case .If, .Let, .Switch: is_known &&= i > 0
		case .Case: is_known &&= i == len(node.children) - 1
		case: is_known &&= is_flipped || node.id == .Implies || node.id == .And || node.id == .Or
		}
		if is_known do is_growing(pred, child, is_positive != is_flipped) or_return
	}
	return is_known || clause_error(node, "'%s' uses itself and nothing gets smaller, so it is a recursive set. It can't be used in a negation then, on the left of ==>, or in a forall without a range", pred.name)
}

// Z3 replaces a recursive function by its body until it has no time left. So the clauses are about pred!open, which is the same as the body
// and as pred!closed. Nothing else is known about pred!closed, and it is the one in the body.
define_once :: proc(pred: ^Pred, args: []Term, body: Term) {
	open := apply(pred.open_declaration, ..args[:])
	closed := apply(pred.closed_declaration, ..args[:])
	append(&verifier.definitions_of_preds, for_all(args[:], {pattern(open)}, and(equal(open, closed), equal(open, body))))
	facts := &verifier.definitions_of_preds if pred.result_type.kind == .Bool else &verifier.simple_cases
	above, rest := true_formula, body
	for is_operation(rest, z3.OP_ITE) && !is_about_pred(argument(rest, 0), pred) {
		condition, then, otherwise := argument(rest, 0), argument(rest, 1), argument(rest, 2)
		if is_about_pred(then, pred) do condition, then, otherwise = not(condition), otherwise, then
		if is_about_pred(then, pred) do break
		append(facts, for_all(args[:], {pattern(closed)}, implies(and(above, condition), equal(closed, then))))
		above, rest = and(above, not(condition)), otherwise
	}
}

is_about_pred :: proc(a: Term, pred: ^Pred) -> bool {
	for part in subterms(a) do if is_application(part) do for member in pred.group do if function_of(part) == member.closed_declaration do return true
	return false
}

// Z3 5.1 proves wrong things if there is a forall or an exists in the body of a recursive function: that different({1, 2}, 2) is 1 and also
// 2. So every one of them is a function of its own here, and what that one means is an ordinary forall about all parameters.
define_recursive :: proc(declaration: ^z3.Func_Decl, parameters: []Term, body: Term) {
	places := make([]Term, len(parameters))
	for parameter, i in parameters do places[i] = z3.mk_bound(z3_context, u32(i), sort_in(parameter))
	append(&verifier.recursive_functions, declaration)
	append(&verifier.recursive_bodies, replaced(body, parameters, places))
	Search :: struct { parameters: []Term, using swaps: Swaps }
	search := Search{parameters = parameters}
	walk_terms(body, &search, proc(search: ^Search, a: Term) -> bool {
		if ast_kind(a) != .QUANTIFIER_AST do return true
		parameters := search.parameters
		sorts := make([]^z3.Sort, len(parameters))
		for parameter, i in parameters do sorts[i] = sort_in(parameter)
		named := apply(function(fmt.tprintf("quantifier!%d", len(verifier.quantifiers_in_bodies)), sorts, sort_in(a)), ..parameters)
		append(&verifier.quantifiers_in_bodies, for_all(parameters, {pattern(named)} if len(parameters) > 0 else nil, equal(named, a)))
		swap(search, a, named)
		return false
	})
	known := swapped(body, search)
	verifier.recursive_definitions[declaration] = {slice.clone(parameters), known}
	z3.add_rec_def(z3_context, declaration, u32(len(parameters)), raw_data(parameters), known)
}

with_real_functions :: proc(a: Term) -> Term { return replaced_functions(a, verifier.replaced[:], verifier.replacements[:]) }
