package main

import "base:runtime"
import "core:fmt"
import "core:path/filepath"
import "core:slice"
import "core:strings"

/*
LEMMAS THAT NOBODY HAS WRITTEN

An induction often needs a lemma that is more general than what is to be proved, like for a list that is reversed twice:

	twice :: lemma(a: ^List) { ensures reverse_onto(reverse_onto(a, nil), nil) == a }

So this makes all small terms out of variables and the preds in there, and calculates them for some values, as QuickSpec, HipSpec and
TheSy do. If two of them always are the same then that is a guess, and here this one is among them:

	reverse_onto(reverse_onto(a, b), nil) == reverse_onto(b, a)

Only the smallest one of equal terms is used in bigger ones. The guesses are proved like any other lemma and can use each other.
The ones that were needed are kept in the cache, as if they stood in the file.
*/

Law_Term :: struct {
	pred: ^Pred,
	args: []^Law_Term,
	text, type: string,
	size: int,
	is_variable: bool,
	values: []Sample,
}

Guess :: struct {
	left, right: ^Law_Term,
}

Explorer :: struct {
	using sampler: Sampler,
	preds: [dynamic]^Pred,
	records: map[string]^Record,
	terms: [dynamic]^Law_Term,
	by_values: map[string]^Law_Term,
	guesses: [dynamic]Guess,
	random: u64,
}

SAMPLES :: 24
MAX_SIZE :: 6
MAX_TERMS :: 700
MAX_GUESSES :: 24

explore :: proc(theorem: ^Theorem) -> []string {
	e, texts := Explorer{random = 88172645463325252}, [dynamic]string{}
	if theorem.lemma == nil do for pred in verifier.preds do if uses_the_heap(theorem, pred) do if text := about_visited(pred); text != "" do append(&texts, text)
	if theorem.lemma != nil do find_preds(&e, theorem.lemma.body)
	else {
		for clause in theorem.spec.clauses do if clause.type == .Requires || clause.type == .Ensures do find_preds(&e, clause.prop)
		for invariant in verifier.type_invariants do for clause in invariant.clauses do find_preds(&e, clause.prop)
		is_about_nodes := false
		for pred in e.preds do for type in pred.types do is_about_nodes ||= pred.recursive && type.is_pointer
		if !is_about_nodes do return texts[:]
	}
	if len(e.preds) == 0 do return texts[:]
	types: [dynamic]string
	for pred in e.preds {
		for type in pred.types do if name := name_of_type(pred, type); name != "" && !slice.contains(types[:], name) {
			append(&types, name)
			if type.is_pointer do e.records[name] = record_of_samples(type)
		}
	}
	add_constant(&e, "true", "bool", truth(true))
	names := [?]string{"a", "b", "c", "i", "j", "k", "x", "y", "z"}
	numbers, pointers := 0, 0
	for type in types {
		if strings.has_prefix(type, "^") {
			if e.records[type] == nil do continue
			pointers += 1
			for name in names[:3] if pointers == 1 else names[6:] if pointers == 2 else nil do add_variable(&e, name, type)
			add_constant(&e, "nil", type, {kind = .Nil})
		} else if type == ANY_TYPE {
			for name in ([]string{"u", "v"}) do add_variable(&e, name, type)
		} else if numbers == 0 {
			numbers += 1
			for name in names[3:5] do add_variable(&e, name, type)
		}
	}
	if numbers == 0 do for pred in e.preds do if is_number_type(pred.result.name) do numbers += 1
	if numbers > 0 do add_constant(&e, "0", "Zahl", number(0))
	for size in 2..=MAX_SIZE {
		for pred in e.preds {
			chosen := make([]^Law_Term, len(pred.params))
			combine(&e, pred, chosen, 0, size - 1)
		}
		if numbers > 0 do add_sums(&e, size)
	}
	slice.stable_sort_by(e.guesses[:], proc(a, b: Guess) -> bool { return a.left.size + a.right.size < b.left.size + b.right.size })
	kept, worth: [dynamic]Guess
	for guess in e.guesses {
		if len(worth) == 4 * MAX_GUESSES do break
		is_known := false
		for lemma in verifier.lemmas do is_known ||= says_the_same(guess, lemma)
		for other in kept do is_known ||= is_instance(guess, other)
		for other in e.guesses do is_known ||= is_instance(guess, other) && !is_instance(other, guess)
		if is_known do continue
		append(&kept, guess)
		if term := guess.left; term.pred != nil && term.pred.recursive && !term.pred.can_stay && term.pred.shrinking >= 0 && term.args[term.pred.shrinking].pred == nil && !term.args[term.pred.shrinking].is_variable do continue
		append(&worth, guess)
	}
	rules: [dynamic]Rule
	for lemma in verifier.lemmas do if rule, is_rule := rule_of_lemma(&e, lemma); is_rule && lemma != theorem.lemma do append(&rules, rule)
	laws, others := find_laws(&e, worth[:], rules[:])
	for guess in laws do if text := text_of_guess(guess); text != "" do append(&texts, text)
	if theorem.lemma != nil do for guess in others do if text := text_of_guess(guess); text != "" && len(texts) < MAX_GUESSES do append(&texts, text)
	return texts[:]
}

uses_the_heap :: proc(theorem: ^Theorem, pred: ^Pred) -> bool {
	if !pred.recursive || pred.is_polymorphic || pred.visits == nil || pred.visits.body == nil do return false
	for lemma in verifier.lemmas do for node in nodes_in(lemma.body) do if slice.contains(node.meanings, pred.visits) do return false // somebody has written what is worth to know
	for clause in clauses_of(theorem) do for node in nodes_in(clause.prop) do if slice.contains(node.meanings, pred) do return true
	return false
}

/*
bst :: pred(x: ^Node, low, high: int) { x == nil || low < x.key && x.key < high && bst(x.left, low, x.key) && bst(x.right, x.key, high) }

What it says about its first node is often true for every node that it looks at:

	requires bst(x, low, high) && visits(bst(x, low, high), node_)
	ensures node_ != nil && low < node_.key && node_.key < high
*/
about_visited :: proc(pred: ^Pred) -> string {
	said :: proc(pred: ^Pred, node: ^Ast_Node) -> ^Ast_Node {
		asks_itself := false
		for part in nodes_in(node) do asks_itself ||= slice.contains(part.meanings, pred)
		#partial switch node.id {
		case .And: return both(said(pred, first(node)), said(pred, last(node)))
		case .Or, .Implies: if asks_itself do return both(opposite_of(copy_of_tree(first(node))) if node.id == .Or else copy_of_tree(first(node)), said(pred, last(node)))
		}
		return copy_of_tree(node) if !asks_itself else nil
	}
	both :: proc(a, b: ^Ast_Node) -> ^Ast_Node { return b if a == nil else a if b == nil else join_nodes(.And, a, b) }
	says := said(pred, pred.body)
	count := len(pred.visits.params) - len(pred.visits.lengths) - len(pred.visits.columns)
	at := -1
	for name, i in pred.params[:count-1] do if is_into_heap(pred, i) && at < 0 do at = i
	if says == nil || at < 0 || !mentions(says, pred.params[at]) do return ""
	params: [dynamic]string
	found := "node_"
	for slice.contains(pred.params[:], found) do found = fmt.aprintf("%s_", found)
	for name, i in pred.params[:count-1] do append(&params, fmt.aprintf("%s: %s", name, text_of_type_name(pred.types[i])))
	use := fmt.aprintf("%s(%s)", pred.name, strings.join(pred.params[:count-1], ", "))
	says = with_value(says, pred.params[at], make_node(.Ident, pred.place.line, found))
	return fmt.aprintf("(%s, %s: %s) {{ requires %s && %s(%s, %s) ensures %s }}", strings.join(params[:], ", "), found, text_of_type_name(pred.types[at]), use, VISITS, use, found, text_of_new_node(says))
}

find_preds :: proc(e: ^Explorer, node: ^Ast_Node) {
	MAX_PREDS :: 5
	if node == nil do return
	if is_call(node) do for pred in node.meanings do if !slice.contains(e.preds[:], pred) && len(e.preds) < MAX_PREDS {
		is_possible := pred.body != nil && !pred.failed && len(pred.params) > 0
		for type in pred.types do is_possible &&= name_of_type(pred, type) != ""
		if is_possible do append(&e.preds, pred)
		if is_possible || !pred.recursive do find_preds(e, pred.body)
	}
	for child in node.children do find_preds(e, child)
}

ANY_TYPE :: "T" // whatever a pred calls it. For the samples it is int.

name_of_type :: proc(pred: ^Pred, type: Type_Name) -> string {
	if is_given(type) || type.is_map || type.is_elements do return ""
	if type.is_pointer {
		if len(type.arguments) == 0 do return fmt.aprintf("^%s", without_file(type.name))
		return fmt.aprintf("^%s(%s)", without_file(type.name), ANY_TYPE) if len(type.arguments) == 1 && is_any_type(pred, type.arguments[0]) else ""
	}
	if is_any_type(pred, type) do return ANY_TYPE
	return type.name if type.name == "Nat" || type.name == "Zahl" || type.name == "int" else ""
}

is_any_type :: proc(pred: ^Pred, type: Type_Name) -> bool {
	if !is_just_a_name(type) || len(type.arguments) > 0 do return false
	if type.is_polymorphic do return true
	for other in pred.types {
		if other.is_polymorphic && other.name == type.name do return true
		for argument in other.arguments do if argument.is_polymorphic && argument.name == type.name do return true
	}
	return false
}

record_of_samples :: proc(type: Type_Name) -> ^Record { return read_record(type.name, {type_int} if len(type.arguments) == 1 else nil) }
is_number_type :: proc(type: string) -> bool { return type == "Nat" || type == "Zahl" || type == "int" }

random_below :: proc(e: ^Explorer, n: int) -> int {
	e.random ~= e.random << 13
	e.random ~= e.random >> 7
	e.random ~= e.random << 17
	return int(e.random >> 1) % n
}

random_sample :: proc(e: ^Explorer, type: ^Type, nodes: int) -> Sample {
	#partial switch type.kind {
	case .Bool: return truth(random_below(e, 2) == 1)
	case .Int:  return number(random_below(e, 5))
	case .Pointer:
		if nodes <= 0 do return {kind = .Nil}
		fields := make([]Sample, len(type.record.fields))
		for field, i in type.record.fields do fields[i] = random_sample(e, field.type, nodes - 1 if random_below(e, 5) > 0 else 0)
		return make_sample(e, type.record, fields)
	}
	return {}
}

add_constant :: proc(e: ^Explorer, text, type: string, value: Sample) {
	values := make([]Sample, SAMPLES)
	slice.fill(values, value)
	add_term(e, new_clone(Law_Term{text = text, type = type, size = 1, values = values}))
}

add_variable :: proc(e: ^Explorer, name, type: string) {
	values := make([]Sample, SAMPLES)
	for &value, i in values {
		if is_number_type(type) || type == ANY_TYPE do value = number(random_below(e, 5))
		else do value = random_sample(e, type_of_pointer(e.records[type]), random_below(e, 4))
	}
	add_term(e, new_clone(Law_Term{text = name, type = type, size = 1, is_variable = true, values = values}))
}

add_term :: proc(e: ^Explorer, term: ^Law_Term) {
	key := fmt.aprint("number" if is_number_type(term.type) else term.type, term.values)
	if other := e.by_values[key]; other != nil {
		append(&e.guesses, Guess{term, other})
		return
	}
	e.by_values[key] = term
	append(&e.terms, term)
}

combine :: proc(e: ^Explorer, pred: ^Pred, chosen: []^Law_Term, position, size: int) {
	if len(e.terms) >= MAX_TERMS do return
	if position == len(chosen) {
		if size != 0 do return
		values := make([]Sample, SAMPLES)
		args := make([]Sample, len(chosen))
		for &value, i in values {
			for term, j in chosen do args[j] = term.values[i]
			runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
			result, ok := sample_pred(e, pred, args)
			if !ok do return
			value = result
		}
		builder := strings.builder_make()
		fmt.sbprintf(&builder, "%s(", pred.name)
		total := 1
		for term, i in chosen {
			fmt.sbprintf(&builder, "%s%s", ", " if i > 0 else "", term.text)
			total += term.size
		}
		strings.write_string(&builder, ")")
		type := name_of_type(pred, pred.result) if pred.result.name != "" else "bool"
		if type == "" do type = "bool"
		add_term(e, new_clone(Law_Term{pred = pred, args = slice.clone(chosen), text = strings.to_string(builder), type = type, size = total, values = values}))
		return
	}
	type := name_of_type(pred, pred.types[position])
	rest := len(chosen) - position - 1
	for i := 0; i < len(e.terms); i += 1 {
		term := e.terms[i]
		if term.size > size - rest do break
		if term.type != type && !(is_number_type(type) && is_number_type(term.type)) do continue
		if rest == 0 && term.size != size do continue
		chosen[position] = term
		combine(e, pred, chosen, position + 1, size - term.size)
	}
}

add_sums :: proc(e: ^Explorer, size: int) {
	count := len(e.terms)
	for i in 0..<count do for j in i..<count {
		a, b := e.terms[i], e.terms[j]
		if a.size + b.size + 1 != size || !is_number_type(a.type) || !is_number_type(b.type) || a.text == "0" || len(e.terms) >= MAX_TERMS do continue
		values := make([]Sample, len(a.values))
		for &value, k in values do value = number(a.values[k].n + b.values[k].n)
		add_term(e, new_clone(Law_Term{pred = &the_sum, args = slice.clone([]^Law_Term{a, b}), text = fmt.aprintf("%s + %s", a.text, b.text), type = "Zahl", size = size, values = values}))
	}
}

says_the_same :: proc(guess: Guess, lemma: ^Pred) -> bool {
	is_same :: proc(term: ^Law_Term, node: ^Ast_Node) -> bool {
		if term.pred == nil do return node.type == .Ident && term.is_variable == (node.text != "nil") || node.type == .Int && node.text == term.text
		if (node.id != .Plus) if term.pred == &the_sum else (node.type != .Func || node.text != term.pred.name) do return false
		if len(node.children) != len(term.args) do return false
		for arg, i in term.args do if !is_same(arg, node.children[i]) do return false
		return true
	}
	return lemma.body.id == .Eq && (is_same(guess.left, lemma.body.children[0]) && is_same(guess.right, last(lemma.body)) || is_same(guess.right, lemma.body.children[0]) && is_same(guess.left, last(lemma.body)))
}

is_instance :: proc(guess, of: Guess) -> bool {
	known: map[string]^Law_Term
	if matches_term(guess.left, of.left, &known) && matches_term(guess.right, of.right, &known) do return true
	clear(&known)
	return matches_term(guess.left, of.right, &known) && matches_term(guess.right, of.left, &known)
}

text_of_guess :: proc(guess: Guess) -> string {
	variables: [dynamic]^Law_Term
	find_variables(guess.left, &variables)
	find_variables(guess.right, &variables)
	if len(variables) == 0 do return ""
	is_generic := false
	builder := strings.builder_make()
	strings.write_string(&builder, "(")
	for variable, i in variables {
		if i > 0 do strings.write_string(&builder, ", ")
		strings.write_string(&builder, variable.text)
		if i + 1 < len(variables) && variables[i+1].type == variable.type do continue
		type := variable.type
		if !is_generic && (type == ANY_TYPE || strings.has_suffix(type, "(" + ANY_TYPE + ")")) {
			is_generic = true
			type, _ = strings.replace(type, ANY_TYPE + ")" if type != ANY_TYPE else ANY_TYPE, "$" + ANY_TYPE + ")" if type != ANY_TYPE else "$" + ANY_TYPE, 1)
		}
		fmt.sbprintf(&builder, ": %s", type)
	}
	if guess.right.text == "true" do fmt.sbprintf(&builder, ") {{ ensures %s }}", guess.left.text)
	else do fmt.sbprintf(&builder, ") {{ ensures %s == %s }}", guess.left.text, guess.right.text)
	return strings.to_string(builder)
}

add_found_lemma :: proc(pkg: ^Package, text: string, line: int) -> ^Theorem {
	key := fmt.aprintf("%s@%s", text, filepath.stem(source_of(line).path))
	for other in pkg.verifier.lemma_theorems do if other.key == key do return other
	be_quiet()
	spec: Spec
	parse_clauses(&spec, fmt.aprintf("found :: lemma%s", text), line)
	if spec.broken || len(spec.lemmas) != 1 {
		if options.attempts do log_line("  this guess for a lemma can't be read: %s", text)
		return nil
	}
	lemma := spec.lemmas[0]
	lemma.name, lemma.place.text, lemma.text = key, text, text
	for &type in lemma.types do rename_type(&type, source_of(line))
	rename_inside(lemma)
	narrow_meanings(lemma)
	theorem := new(Theorem)
	theorem.key, theorem.name, theorem.lemma, theorem.owner, theorem.is_discovered = key, text, lemma, pkg, true
	theorem.entry = new_log_entry()
	for list in ([]^[]^Theorem{&verifier.lemma_theorems, &verifier.all}) do list^ = slice.concatenate([][]^Theorem{list^, {theorem}})
	append(&verifier.lemmas, lemma)
	add_source(&verifier.cache, key, text, line)
	return theorem
}

forget_found_lemmas :: proc(pkg: ^Package) {
	is_used: map[^Theorem]bool
	for theorem in pkg.verifier.all do if is_proved(theorem) && !theorem.is_discovered do mark(&is_used, theorem)
	mark :: proc(is_used: ^map[^Theorem]bool, theorem: ^Theorem) {
		if is_used[theorem] do return
		is_used[theorem] = true
		for callee in theorem.calls do mark(is_used, callee)
	}
	all: [dynamic]^Theorem
	for theorem in pkg.verifier.all do if !theorem.is_discovered || is_used[theorem] do append(&all, theorem)
	pkg.verifier.all = all[:]
}
