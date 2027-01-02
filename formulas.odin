package main

import "base:runtime"
import "core:fmt"
import "core:slice"
import "core:strconv"
import "z3"

/*
There is one context, because every theorem is proved in a process of its own. What can be seen to be true or false right away is
simplified here, so nothing else has to look for that.
*/

Term :: ^z3.Ast

z3_context: ^z3.Context
int_sort: ^z3.Sort
bool_sort: ^z3.Sort
true_formula: Term
false_formula: Term

// These tables belong to the context. A snapshot of Verifier must
// never restore a stale map header after a speculative proof grows it.
contains_binder: map[Term]bool

// Interned types survive a change of solver or arithmetic mode. These
// handles belong to just one context, including the tuple used for a
// slice inside a record. Keep them outside speculative Verifier copies.
Type_Encodings :: struct {
	sorts: map[^Type]^z3.Sort,
	limits: map[^Type]^z3.Func_Decl,
	slices: map[^Type]Kept_Slice,
}

encodings: Type_Encodings

start_z3 :: proc() {
	contains_binder, has_cases = {}, {}
	encodings = {}
	if verifier != nil do verifier.memories = {}
	for &type in types_in_arena() {
		if type.record != nil do type.record.sort, type.record.pointer_sort = nil, nil
		if type.enumeration != nil do type.enumeration.sort = nil
		if type.unknown != nil do type.unknown.sort, type.unknown.low, type.unknown.high = nil, nil, nil
	}
	if options.log_z3 do for name in ([]cstring{"pp.min_alias_size", "pp.max_depth"}) do z3.global_param_set(name, "1000000") // its abbreviations are a!1 and so on, like some of the names here
	config := z3.mk_config()
	defer z3.del_config(config)
	when !HAS_TIMERS do z3.set_param_value(config, "timeout", "30000") // milliseconds
	z3_context = z3.mk_context(config)
	z3.set_error_handler(z3_context, proc "c" (ctx: ^z3.Context, code: i32) {
		context = runtime.default_context()
		fmt.eprintfln("Z3 doesn't accept a formula%s: %s", fmt.tprintf(" in %s", verifier.theorem.name) if verifier != nil && verifier.theorem != nil else "", z3.get_error_msg(ctx, code))
		end_now(1)
	})
	int_sort = z3.mk_int_sort(z3_context)
	bool_sort = z3.mk_bool_sort(z3_context)
	real_sort = z3.mk_real_sort(z3_context)
	true_formula = z3.mk_true(z3_context)
	false_formula = z3.mk_false(z3_context)
}

not :: proc(a: Term) -> Term {
	if a == true_formula do return false_formula
	if a == false_formula do return true_formula
	return z3.mk_not(z3_context, a)
}

and :: proc(a, b: Term) -> Term {
	if a == true_formula || b == false_formula do return b
	if b == true_formula || a == false_formula do return a
	return z3.mk_and(z3_context, 2, raw_data([]Term{a, b}))
}

// Paths grow by appending facts on the right. Check recent facts
// directly, leaving nested formulas and older facts to the solver.
follows_by_conjunction :: proc(path, goal: Term) -> bool {
	p := path
	for _ in 0..<32 {
		if p == goal do return true
		if !is_operation(p, z3.OP_AND) || argument_count(p) != 2 do return false
		if argument(p, 1) == goal do return true
		p = argument(p, 0)
	}
	return p == goal
}

all_of :: proc(parts: []Term) -> Term { return z3.mk_and(z3_context, u32(len(parts)), raw_data(parts)) if len(parts) > 0 else true_formula }

or :: proc(a, b: Term) -> Term {
	if a == false_formula || b == true_formula do return b
	if b == false_formula || a == true_formula do return a
	return z3.mk_or(z3_context, 2, raw_data([]Term{a, b}))
}

// One of two paths. What they have in common stays in front of the 'or', so that it is known without looking at both.
either :: proc(a, b: Term) -> Term {
	is_longer :: proc(path: Term) -> bool { return is_operation(path, z3.OP_AND) && argument_count(path) == 2 }
	since :: proc(path, common: Term) -> Term { return true_formula if path == common else and(since(argument(path, 0), common), argument(path, 1)) }
	ways := make(map[Term]bool, context.temp_allocator)
	for path := a;; path = argument(path, 0) {
		ways[path] = true
		if !is_longer(path) do break
	}
	common := b
	for !ways[common] {
		if !is_longer(common) do return or(a, b)
		common = argument(common, 0)
	}
	left, right := since(a, common), since(b, common)
	return common if left == not(right) || right == not(left) else and(common, or(left, right))
}

// What is true on this way and false on all the others. A path also has everything that was assumed on the way, and with a forall in the condition of
// an if_then_else Z3 gives up. Most of the time the ways come from an 'if', so its condition says enough.
what_separates :: proc(way: Term, others: []Term) -> Term {
	parts, separating := conjuncts(way), true_formula
	search: for other in others {
		theirs := conjuncts(other)
		for part in parts do for its in theirs do if part == not(its) || its == not(part) {
			separating = and(separating, part)
			continue search
		}
		return way
	}
	return separating
}

implies :: proc(a, b: Term) -> Term {
	if a == true_formula || b == true_formula do return b
	if a == false_formula do return true_formula
	return z3.mk_implies(z3_context, a, b)
}

if_then_else :: proc(condition, a, b: Term) -> Term {
	if condition == true_formula || a == b do return a
	if condition == false_formula do return b
	if b == false_formula do return and(condition, a)
	if a == true_formula do return or(condition, b)
	if !is_made(a) || !is_made(b) do return z3.mk_ite(z3_context, condition, a, b)
	// Two records become one, so what is the same in both has no cases. Both are written out: what a variable has in a field isn't known to fit, see as_int().
	fields := make([]Term, argument_count(a), context.temp_allocator)
	for &field, i in fields do field = if_then_else(condition, argument(a, i), argument(b, i))
	return apply(function_of(a), ..fields)
}

equal :: proc(a, b: Term) -> Term {
	if a == b do return true_formula
	if is_one_value(a) && is_one_value(b) do return false_formula
	for pair in ([2][2]Term{{a, b}, {b, a}}) do if is_one_value(pair[0]) && is_operation(pair[1], z3.OP_ITE) {
		yes, no := argument(pair[1], 1), argument(pair[1], 2)
		if is_one_value(yes) || is_one_value(no) do return if_then_else(argument(pair[1], 0), equal(yes, pair[0]), equal(no, pair[0]))
	}
	return z3.mk_eq(z3_context, a, b)
}

// A number, or a member of an enum
is_one_value :: proc(a: Term) -> bool { return ast_kind(a) == .NUMERAL_AST || is_operation(a, z3.OP_DT_CONSTRUCTOR) && argument_count(a) == 0 }

// A record with the values of its fields. A union has more than one constructor.
is_made :: proc(a: Term) -> bool {
	return is_operation(a, z3.OP_DT_CONSTRUCTOR) && argument_count(a) > 0 && z3.get_datatype_sort_num_constructors(z3_context, sort_in(a)) == 1
}

simplified :: proc(a: Term) -> Term { return z3.simplify(z3_context, a) }
int_const :: proc(n: i64) -> Term { return z3.mk_int64(z3_context, n, int_sort) }

// For names in formulas. An address would be another one in each run, and what Z3 does depends on the names: a proof that has worked once
// has to work again.
number_of :: proc(thing: rawptr) -> int {
	@(static) numbers: map[rawptr]int
	if thing not_in numbers {
		context.allocator = permanent_allocator
		numbers[thing] = len(numbers) + 1
	}
	return numbers[thing]
}

at_most :: proc(a, b: Term) -> Term {
	if x, y, known := both_known(a, b); known do return true_formula if x <= y else false_formula
	return z3.mk_le(z3_context, a, b)
}

less :: proc(a, b: Term) -> Term { if x, y, known := both_known(a, b); known do return true_formula if x < y else false_formula; return z3.mk_lt(z3_context, a, b) }

add :: proc(a, b: Term) -> Term { return z3.mk_add(z3_context, 2, raw_data([]Term{a, b})) }
sub :: proc(a, b: Term) -> Term { return z3.mk_sub(z3_context, 2, raw_data([]Term{a, b})) }
multiply :: proc(a, b: Term) -> Term { return z3.mk_mul(z3_context, 2, raw_data([]Term{a, b})) }

known_number :: proc(a: Term) -> (n: i64, known: bool) {
	if a == nil || ast_kind(a) != .NUMERAL_AST || sort_in(a) != int_sort do return
	known = z3.get_numeral_int64(z3_context, a, &n)
	return
}

// Also if it's too large for an int
known_integer :: proc(a: Term) -> (n: i128, known: bool) {
	if small, is_small := known_number(a); is_small do return i128(small), true
	if a == nil || ast_kind(a) != .NUMERAL_AST || sort_in(a) != int_sort do return
	text := string(z3.get_numeral_string(z3_context, a))
	if len(text) > MOST_DIGITS do return
	return strconv.parse_i128_of_base(text, 10)
}
MOST_DIGITS :: 38 // of an i128
LARGEST_KNOWN :: 1 << 125 // the ones above that stand for no limit

both_known :: proc(a, b: Term) -> (x, y: i64, known: bool) {
	x = known_number(a) or_return
	y = known_number(b) or_return
	return x, y, true
}

element_at :: proc(elements, index: Term) -> Term { return z3.mk_select(z3_context, elements, index) }
with_element :: proc(elements, index, element: Term) -> Term { return z3.mk_store(z3_context, elements, index, element) }

Table_Run :: struct {
	first: i64, // it goes on until the next one begins
	value: Term,
}

/*
table[i], where the table is {0..=127 = 1, 128..=193 = 2, ...} and nobody writes to it. With all of its writes in there Z3 would get them each time
that something is read, so it gets the runs of equal elements. It is asked first in which half of them i is, and so on.
*/
element_in_table :: proc(elements, index: Term) -> Term {
	LEAST_ELEMENTS :: 8
	if elements not_in verifier.runs_in_tables {
		found: map[i64]Term
		places: [dynamic]i64
		defer delete(found)
		defer delete(places)
		rest := elements
		for is_operation(rest, z3.OP_STORE) && argument_count(rest) == 3 {
			place, is_known := known_integer(argument(rest, 1))
			if !is_known do break
			if at := i64(place); at not_in found {
				found[at] = argument(rest, 2)
				append(&places, at)
			}
			rest = argument(rest, 0)
		}
		runs: [dynamic]Table_Run
		if len(places) >= LEAST_ELEMENTS && is_operation(rest, z3.OP_CONST_ARRAY) {
			outside := argument(rest, 0)
			slice.sort(places[:])
			append(&runs, Table_Run{min(i64), outside})
			for at, i in places {
				if i > 0 && places[i-1] + 1 < at && runs[len(runs)-1].value != outside do append(&runs, Table_Run{places[i-1] + 1, outside})
				if runs[len(runs)-1].value != found[at] do append(&runs, Table_Run{at, found[at]})
			}
			if runs[len(runs)-1].value != outside do append(&runs, Table_Run{places[len(places)-1] + 1, outside})
		}
		verifier.runs_in_tables[elements] = runs[:]
	}
	runs := verifier.runs_in_tables[elements]
	if len(runs) == 0 do return element_at(elements, index)
	known := verifier.intervals[index] or_else ANYTHING
	bits := verifier.unsigned_numbers[index]
	if bits != nil do known = {0, 1 << z3.get_bv_sort_size(z3_context, sort_in(bits)) - 1}
	if n, is_known := known_integer(index); is_known do known = {n, n}
	for len(runs) > 1 && i128(runs[1].first) <= known.low do runs = runs[1:]
	for len(runs) > 1 && i128(runs[len(runs)-1].first) > known.high do runs = runs[:len(runs)-1]
	search :: proc(runs: []Table_Run, index, bits: Term) -> Term {
		if len(runs) == 1 do return runs[0].value
		half := len(runs) / 2
		first := runs[half].first
		is_behind := not(z3.mk_bvult(z3_context, bits, z3.mk_unsigned_int64(z3_context, u64(first), sort_in(bits)))) if bits != nil else at_most(int_const(first), index)
		return if_then_else(is_behind, search(runs[half:], index, bits), search(runs[:half], index, bits))
	}
	return search(runs, index, bits)
}

symbol :: proc(name: string) -> ^z3.Symbol { return z3.mk_string_symbol(z3_context, fmt.ctprint(name)) }

function :: proc(name: string, parameters: []^z3.Sort, result: ^z3.Sort) -> ^z3.Func_Decl {
	return z3.mk_func_decl(z3_context, symbol(name), u32(len(parameters)), raw_data(parameters), result)
}

apply :: proc(f: ^z3.Func_Decl, arguments: ..Term) -> Term {
	return z3.mk_app(z3_context, f, u32(len(arguments)), raw_data(arguments))
}

fresh_constant :: proc(name: string, sort: ^z3.Sort) -> Term { return z3.mk_fresh_const(z3_context, fmt.ctprint(name), sort) }
pattern :: proc(terms: ..Term) -> ^z3.Pattern { return z3.mk_pattern(z3_context, u32(len(terms)), raw_data(terms)) }

for_all :: proc(variables: []Term, patterns: []^z3.Pattern, body: Term, weight: u32 = 0) -> Term {
	if len(variables) == 0 || body == true_formula do return body
	body := with_fewer_cases_inside(body)
	if body == true_formula do return body
	return z3.mk_forall_const(z3_context, weight, u32(len(variables)), raw_data(variables), u32(len(patterns)), raw_data(patterns), body)
}

sorts_of :: proc(terms: []Term) -> []^z3.Sort {
	sorts := make([]^z3.Sort, len(terms))
	for &sort, i in sorts do sort = sort_in(terms[i])
	return sorts
}

ast_kind :: proc(a: Term) -> z3.Ast_Kind { return z3.get_ast_kind(z3_context, a) }
is_application :: proc(a: Term) -> bool { return ast_kind(a) == .APP_AST }
function_of :: proc(a: Term) -> ^z3.Func_Decl { return z3.get_app_decl(z3_context, a) }
function_kind :: proc(f: ^z3.Func_Decl) -> i32 { return i32(z3.get_decl_kind(z3_context, f)) }
argument_count :: proc(a: Term) -> int { return int(z3.get_app_num_args(z3_context, a)) }
argument :: proc(a: Term, i: int) -> Term { return z3.get_app_arg(z3_context, a, u32(i)) }
arguments :: proc(a: Term) -> []Term {
	parts := make([]Term, argument_count(a))
	for &part, i in parts do part = argument(a, i)
	return parts
}
// How often one of the parts is there, if everything that is used twice is written twice
times_written :: proc(a: Term, parts: []Term, known: ^map[Term]int) -> (times: int) {
	if slice.contains(parts, a) do return 1
	if before, is_known := known[a]; is_known do return before
	if !is_application(a) do return 0 if ast_kind(a) != .QUANTIFIER_AST else 1000
	for i in 0..<argument_count(a) do times = min(times + times_written(argument(a, i), parts, known), 1000)
	known[a] = times
	return
}

is_operation :: proc(a: Term, operation: i32) -> bool { return is_application(a) && function_kind(function_of(a)) == operation }
sort_in :: proc(a: Term) -> ^z3.Sort { return z3.get_sort(z3_context, a) }
is_forall :: proc(a: Term) -> bool { return ast_kind(a) == .QUANTIFIER_AST && z3.is_quantifier_forall(z3_context, a) }
body_of :: proc(quantifier: Term) -> Term { return z3.get_quantifier_body(z3_context, quantifier) }

// Everything in it, each only once. What is in a term is left out if 'visit' returns false.
walk_terms :: proc(term: Term, data: ^$T, visit: proc(data: ^T, term: Term) -> bool) {
	go :: proc(term: Term, data: ^T, visit: proc(data: ^T, term: Term) -> bool, seen: ^map[Term]bool) {
		if seen[term] do return
		seen[term] = true
		if visit(data, term) && is_application(term) do for i in 0..<argument_count(term) do go(argument(term, i), data, visit, seen)
	}
	seen := make(map[Term]bool, context.temp_allocator)
	go(term, data, visit, &seen)
}

subterms :: proc(term: Term) -> []Term {
	found := make([dynamic]Term, context.temp_allocator)
	walk_terms(term, &found, proc(found: ^[dynamic]Term, term: Term) -> bool { append(found, term); return true })
	return found[:]
}

replaced :: proc(a: Term, from, to: []Term) -> Term {
	return z3.substitute(z3_context, a, u32(len(from)), raw_data(from), raw_data(to)) if len(from) > 0 else a
}

Swaps :: struct { from, to: [dynamic]Term }
swap :: proc(swaps: ^Swaps, from, to: Term) {
	append(&swaps.from, from)
	append(&swaps.to, to)
}
swapped :: proc(a: Term, swaps: Swaps) -> Term { return replaced(a, swaps.from[:], swaps.to[:]) }

replaced_functions :: proc(a: Term, from: []^z3.Func_Decl, to: []Term) -> Term {
	return z3.substitute_funs(z3_context, a, u32(len(from)), raw_data(from), raw_data(to)) if len(from) > 0 else a
}

Setting :: struct { name: string, value: union { bool, u32, string } }

make_settings :: proc(all: ..Setting) -> ^z3.Params {
	settings := z3.mk_params(z3_context)
	z3.params_inc_ref(z3_context, settings)
	add_settings(settings, ..all)
	return settings
}

add_settings :: proc(settings: ^z3.Params, all: ..Setting) {
	for one in all do switch value in one.value {
	case bool: z3.params_set_bool(z3_context, settings, symbol(one.name), value)
	case u32:  z3.params_set_uint(z3_context, settings, symbol(one.name), value)
	case string: z3.params_set_symbol(z3_context, settings, symbol(one.name), symbol(value))
	}
}

@(deferred_out = delete_solver)
quick_solver :: proc(milliseconds: u32, more: ..Setting) -> ^z3.Solver {
	solver := z3.mk_simple_solver(z3_context)
	z3.solver_inc_ref(z3_context, solver)
	settings := make_settings({"smt.mbqi", false}, {"timeout", milliseconds})
	add_settings(settings, ..more)
	z3.solver_set_params(z3_context, solver, settings)
	return solver
}
delete_solver :: proc(solver: ^z3.Solver) { z3.solver_dec_ref(z3_context, solver) }

@(deferred_out = delete_model)
model_of :: proc(solver: ^z3.Solver) -> ^z3.Model {
	model := z3.solver_get_model(z3_context, solver)
	z3.model_inc_ref(z3_context, model)
	return model
}
delete_model :: proc(model: ^z3.Model) { z3.model_dec_ref(z3_context, model) }

add_once :: proc(list: ^[dynamic]$T, one: T) -> (is_new: bool) {
	is_new = !slice.contains(list[:], one)
	if is_new do append(list, one)
	return
}

// Several checks share their path and most of its subterms. Z3 terms
// are immutable within the context of a theorem.
contains_quantifier :: proc(a: Term) -> (found: bool) {
	if cached, ok := contains_binder[a]; ok do return cached
	if ast_kind(a) == .QUANTIFIER_AST do return true
	if !is_application(a) do return false
	for i in 0..<argument_count(a) do if contains_quantifier(argument(a, i)) {
		found = true
		break
	}
	contains_binder[a] = found
	return
}
