package main

import "core:fmt"
import "core:slice"
import "core:time"
import "core:strconv"
import "core:strings"
import "z3"

log_example :: proc(solver: ^z3.Solver, check: Check) {
	model := model_of(solver)
	if len(check.env) == 0 && check.result.ast == nil {
		log_line("  there is no parameter that it could depend on")
		return
	}
	is_near_limit = false
	parts: [dynamic]string
	print_part :: proc(parts: ^[dynamic]string, model: ^z3.Model, name: string, value: Value) {
		append(parts, fmt.aprintf("%s%s", name, text_of_value(model, value)))
	}
	is_about :: proc(ghost: string) -> bool {
		if verifier.theorem.changed_ghosts[ghost] do return true
		for clause in clauses_of(verifier.theorem) do if clause.prop != nil && mentions(clause.prop, ghost) do return true
		return false
	}
	for param in verifier.entry do if param.ghost_type == nil || is_about(param.name) do print_part(&parts, model, fmt.tprintf("%s = ", param.name), {type = type_nil} if param.is_nil != nil && value_in(model, param.is_nil) == true_formula else param.value)
	for binding, i in check.env {
		if i < len(verifier.entry) && binding.value.ast == verifier.entry[i].value.ast do continue
		if binding.name[0] == '#' do continue
		print_part(&parts, model, fmt.tprintf("%s%s = ", "then " if i < len(verifier.entry) else "", binding.name), binding.value)
	}
	if check.result.ast != nil do print_part(&parts, model, "returns ", check.result)
	log_line("    %s", strings.join(parts[:], ", "))
	if check.round != nil && len(check.round.env) > 0 {
		log("    and a round of the loop on line %d begins with ", line_in_file(check.round.line))
		for binding, i in check.round.env {
			if i > 0 do log(", ")
			log("%s = ", binding.name)
			print_value(model, binding.value)
		}
		log_line("")
	}
}

text_of_value :: proc(model: ^z3.Model, value: Value, depth := 0) -> string {
	start := len(log_entry.open.buf)
	print_value(model, value, depth)
	text := strings.clone(string(log_entry.open.buf[start:]))
	resize(&log_entry.open.buf, start)
	return text
}

is_near_limit: bool
prints_everything: bool
has_unknown_number: bool

number_in :: proc(model: ^z3.Model, a: Term) -> string {
	value := value_in(model, a)
	has_unknown_number ||= !is_number(value)
	return string(z3.get_numeral_string(z3_context, value)) if is_number(value) else "?"
}

// The model has one for everything, because what doesn't matter gets any.
value_in :: proc(model: ^z3.Model, a: Term) -> Term {
	value: Term
	return value if z3.model_eval(z3_context, model, with_limits(with_shape(revealed(a))), true, &value) else a
}

// What int!(x) is for an x that doesn't fit is free to choose, see as_int(). For an unknown T it is not: T!(x) is also what Odin makes of x there.
has_choice :: proc(type: ^Type) -> bool { return type != type_stored_nat && !is_unknown_number(type) }

// What a function like int!(x) means, and not only what is known about it. A model only knows it for the numbers that the check was about.
with_limits :: proc(a: Term, is_total := false) -> Term {
	names: [dynamic]^z3.Func_Decl
	bodies: [dynamic]Term
	x := z3.mk_bound(z3_context, 0, int_sort)
	for limited in verifier.limited_types do if has_choice(limited.type) {
		append(&names, encodings.limits[limited.type])
		append(&bodies, if_then_else(fits_type(limited.type, x), x, int_const(0) if is_total else apply(encodings.limits[limited.type], x)))
	}
	return without_codes(replaced_functions(a, names[:], bodies[:]))
}

print_number :: proc(model: ^z3.Model, value: Value) {
	value := value
	if is_app_of(value.ast, encodings.limits[value.type]) {
		inside := argument(value.ast, 0)
		if value_in(model, fits_type(value.type, inside)) == true_formula do value.ast = inside
	}
	number := number_in(model, value.ast)
	is_near_limit ||= len(strings.trim_prefix(number, "-")) == 19
	log("%v", number)
}

print_fields :: proc(model: ^z3.Model, value: Value, depth: int) {
	log("{{")
	for field, i in value.record.fields {
		log("%s%s = ", ", " if i > 0 else "", field.name)
		print_value(model, get_field(value, i), depth + 1)
	}
	log("}}")
}

print_value :: proc(model: ^z3.Model, value: Value, depth := 0) {
	SHOWN :: 6
	deepest := 50 if prints_everything else SHOWN
	switch value.kind {
	case .Nil: log("nil")
	case .Member, .Literal:
	case .Bit_Set, .Sized:
		if has_numbers(value.type) do print_number(model, value)
		else do print_bits(value, value_in(model, value.ast))
	case .String: print_string(model, value)
	case .Enum:
		text := strings.trim(string(z3.ast_to_string(z3_context, value_in(model, value.ast))), "|")
		log("%s", text[max(strings.last_index_byte(text, '.'), 0):])
	case .Procedure:
		known := known_value({ast = value_in(model, value.ast)})
		log("%s", "nil" if value_in(model, value.ast) == int_const(0) else name_in_file(known.name) if known != nil else "a procedure")
	case .Unknown, .Map, .Type: log("...")
	case .Int: print_number(model, value)
	case .Real: print_real(model, value)
	case .Bool: log("%v", value_in(model, value.ast) == true_formula)
	case .Union:
		for field, i in value.record.fields do if value_in(model, has_variant(value, i)) == true_formula {
			inside := get_field(value, i)
			if field.type.kind == .Record do log("%s", field.name)
			if field.type.kind == .Pointer && value_in(model, is_nil(inside)) == true_formula do log("(nil)" if prints_everything else fmt.tprintf("(%s)(nil)", field.name))
			else do print_value(model, inside, depth)
			return
		}
		log("nil")
	case .Record, .Pointer:
		if is_map(value) {
			if value.kind == .Pointer && value_in(model, is_nil(value)) == true_formula do log("nil")
			else do print_map(model, value, depth)
			return
		}
		if value.kind == .Pointer {
			is_nil := value_in(model, is_nil(value)) == true_formula
			log("nil" if is_nil else "..." if depth > deepest else "&")
			if is_nil || depth > deepest do return
			if is_holder(value.record) {
				print_value(model, behind(value), depth + 1)
				return
			}
		}
		print_fields(model, value, depth)
	case .Row: print_fields(model, value, depth)
	case .Slice, .Array:

		length := value.length
		if value.kind == .Slice do length, _ = strconv.parse_int(number_in(model, value.len), 10)
		log("[")
		before: string
		times, shown := 0, 0
		end_run :: proc(value: string, times: int, shown: ^int) {
			if times == 0 do return
			if shown^ > 0 do log(", ")
			shown^ += 1
			if times > 1 do log("%d x ", times)
			log("%s", value)
		}
		is_long := length > SHOWN && !prints_everything
		seen := 0
		for ; seen < min(length, 200) && (shown < 2 * SHOWN || prints_everything); seen += 1 {
			now := text_of_value(model, as_int(element_of(value, int_const(i64(seen)))), depth)
			if is_long && now == before && times > 0 {
				times += 1
				continue
			}
			end_run(before, times, &shown)
			before, times = now, 1
		}
		if shown < 2 * SHOWN || prints_everything do end_run(before, times, &shown)
		if seen < length || shown >= 2 * SHOWN && !prints_everything do log(", ... %d in total", length)
		log("]")
	}
}

// If a lemma about lists or trees is wrong then it nearly always is for up to three nodes, and Z3 doesn't begin with the short ones.
can_be_small :: proc() -> bool {
	if verifier.theorem.lemma == nil do return false
	for param in verifier.entry do if param.value.type != nil && is_inductive(param.value.type) do return true
	return false
}

MOST_NODES :: 3
MOST_SHAPES :: 60

Shape :: struct {
	values: []Term,
	nodes: int,
}

shapes_of :: proc(types: []^Type, most: int, limits: ^Term) -> []Shape {
	with_fields :: proc(made: ^[dynamic]Shape, maker: ^z3.Func_Decl, fields: []Param, most, used: int, limits: ^Term) {
		types := make([]^Type, len(fields))
		for field, i in fields do types[i] = field.type
		for shape in shapes_of(types, most - used, limits) do append(made, Shape{slice.clone([]Term{apply(maker, ..shape.values)}), shape.nodes + used})
	}
	all := slice.clone([]Shape{{}})
	for type in types {
		made: [dynamic]Shape
		record := type.record if type.kind == .Record || type.kind == .Pointer || type.kind == .Union else nil
		if type.kind == .Pointer || type.kind == .Union && !record.has_no_nil do append(&made, Shape{slice.clone([]Term{apply(record.make_nil)}), 0})
		#partial switch type.kind {
		case .Record: with_fields(&made, record.make, record.fields, most, 0, limits)
		case .Pointer: if most > 0 do with_fields(&made, record.make_pointer, record.fields, most, 1, limits)
		case .Union:
			used := int(has_itself_inside(record))
			if most >= used do for field, i in record.fields do with_fields(&made, record.makers[i], {field}, most, used, limits)
		case:
			value := fresh_constant("small", sort_of(type))
			if type.kind == .Int {
				number := fresh_constant("small", int_sort)
				value = stored(type, int_value(number)) if type == type_stored_nat else number
				limits^ = and(limits^, is_between(number, {0 if type == type_stored_nat else -1, 4}))
			}
			append(&made, Shape{slice.clone([]Term{value}), 0})
		}
		longer: [dynamic]Shape
		for shape in all do for one in made do if shape.nodes + one.nodes <= most && len(longer) < 10 * MOST_SHAPES do append(&longer, Shape{slice.concatenate([][]Term{shape.values, one.values}), shape.nodes + one.nodes})
		all = longer[:]
	}
	return all
}

// If the shape of a tree is known then every recursive pred can be replaced by its body until none is left, and it's only a question about a
// few numbers. On its own Z3 would go on forever with some of them.
solve_with_shapes :: proc(formula: Term, milliseconds: u32, settings: ^z3.Params) -> (solver: ^z3.Solver, result: z3.LBool) {
	is_whole_example = false
	names: [dynamic]Term
	types: [dynamic]^Type
	limits := true_formula
	for param in verifier.entry do #partial switch param.value.kind {
	case .Pointer, .Union, .Int:
		append(&names, param.value.ast)
		append(&types, param.value.type)
	}
	start := time_of_processor()
	shapes: [dynamic]Shape
	for nodes := 0; nodes <= MOST_NODES && len(shapes) < MOST_SHAPES; nodes += 1 do for shape in shapes_of(types[:], nodes, &limits) do if shape.nodes == nodes do append(&shapes, shape)
	solver = z3.mk_simple_solver(z3_context)
	z3.solver_inc_ref(z3_context, solver)
	for shape, i in shapes[:min(len(shapes), MOST_SHAPES)] {
		known_shape = {names[:], shape.values}
		left := i64(milliseconds) - i64((time_of_processor() - start) / time.Millisecond)
		if left <= 0 do break
		start_timer(u32(left), 100)
		asked := with_limits(with_shape(formula), true)
		stop_timer()
		if asked == false_formula || uses_any_of(asked, verifier.recursive_functions[:]) do continue
		delete_solver(solver)
		solver = z3.mk_simple_solver(z3_context)
		z3.solver_inc_ref(z3_context, solver)
		z3.solver_set_params(z3_context, solver, settings)
		z3.solver_assert(z3_context, solver, and(asked, limits))
		for mark in verifier.marks do if !contains_quantifier(mark) do z3.solver_assert(z3_context, solver, replaced(mark, names[:], shape.values))
		for name, j in names do z3.solver_assert(z3_context, solver, equal(name, shape.values[j]))
		if options.log_z3 do fmt.eprintfln("(reset) ; shape %d\n%s(check-sat)", i, z3.solver_to_string(z3_context, solver))
		result = check_in_time(solver, u32(left))
		if result == .L_TRUE || is_out_of_time do break
	}
	if result != .L_TRUE do known_shape = {}
	is_whole_example = result == .L_TRUE && !slice.any_of_proc(verifier.marks[:], contains_quantifier)
	return
}

known_shape: struct { names, values: []Term }

with_shape :: proc(formula: Term) -> Term {
	MOST_TERMS :: 5000
	if len(known_shape.names) == 0 do return formula
	asked := replaced(with_real_functions(formula), known_shape.names, known_shape.values)
	for _ in 0..<4 * MOST_NODES do if uses_any_of(asked, verifier.recursive_functions[:]) && len(subterms(asked)) < MOST_TERMS {
		asked = simplified(replaced_functions(with_known_parts(asked), verifier.recursive_functions[:], verifier.recursive_bodies[:]))
	}
	return asked
}

with_known_parts :: proc(formula: Term) -> Term {
	parts: [dynamic]Term // each one only once, or two of them would make each other true
	for part in parts_of(formula) do if part != true_formula do add_once(&parts, part)
	if len(parts) <= 1 || slice.contains(parts[:], false_formula) do return formula
	from, to := make([]Term, len(parts)), make([]Term, len(parts))
	for part, i in parts {
		is_negated := is_operation(part, z3.OP_NOT)
		from[i], to[i] = argument(part, 0) if is_negated else part, false_formula if is_negated else true_formula
	}
	all := true_formula
	for part, i in parts do all = and(all, replaced(replaced(part, from[:i], to[:i]), from[i+1:], to[i+1:]))
	return all
}

uses_any_of :: proc(a: Term, functions: []^z3.Func_Decl) -> bool {
	for part in subterms(a) do if is_application(part) && slice.contains(functions, function_of(part)) do return true
	return false
}

is_whole_example: bool
