package main

import "core:encoding/cbor"
import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "core:time"
import "learning"

/*
If a proof fails and there is a loop, then maybe an invariant is missing. Nobody has to have thought of a rule for it:

	1. ideas      what the clauses say, with other variables of the loop in it, all kinds of comparisons, and what a forall can say about
	              a part of a slice. Most of them are nonsense
	2. runs       all of them are compiled into the code, see runs.odin, and thousands of runs throw out what isn't true there
	3. learning   a small network says which of the others look like something that a person would have written, see choices.odin
	4. proof      the best ones are candidates like all the others, so nothing is used that isn't proved
*/
Idea :: struct {
	loop: int, // the offset
	node: ^Ast_Node,
	text: string,
	is_written: bool, // it is one that somebody has written there, for learning
	written: int, // which one of them
	tokens: []learning.Token,
	score: f32,
	group: int, // the same with other operators, so only the one that says the most is needed
	op: string,
	is_empty: [2]int, // the ideas that say that one of its ranges is always empty
	is_probe, is_equation: bool,
	family: u64, // the same for all that only have other names
}

// So that there is something else too among the best ones
MOST_OF_A_FAMILY :: 3

family_of :: proc(idea: Idea) -> u64 {
	family: u64 = 14695981039346656037
	for token, i in idea.tokens {
		if i > 0 && token.kind == 0 do break
		family = (family ~ (u64(token.kind) << 8 | u64(token.child))) * 1099511628211
	}
	return family
}

MOST_IDEAS :: 800 // in a loop
IDEAS_AT_ONCE :: 24
TIMES_SEEN :: 10
MOST_PARAMETERS :: 5
MOST_WAYS_TO_CALL :: 256

Collected_Ideas :: struct {
	ideas: [dynamic]Idea,
	chosen: []Idea,
	is_collecting: bool,
	loops: [dynamic]Seen_Loop,
	runs: int, // that had a chance to break them
}

Seen_Loop :: struct {
	offset: int,
	condition: ^Ast_Node,
	changed: map[string]bool,
	written: []^Ast_Node, // the parts of its invariants
	numbers: []string,
	state: State,
	entry: []Binding,
	line: int,
}

Atom :: struct {
	node: ^Ast_Node,
	text: string,
	is_changed: bool,
}

// a > b is b < a, so that nothing is there twice
canonical :: proc(node: ^Ast_Node) -> ^Ast_Node {
	nothing := 0
	return rewritten(node, &nothing, proc(_: ^int, node: ^Ast_Node) -> bool {
		if node.id != .Gtr && node.id != .Geq do return false
		id: Node_Id = .Less if node.id == .Gtr else .Leq
		left, right := canonical(first(node)), canonical(last(node))
		node.children = make([dynamic]^Ast_Node)
		append(&node.children, right, left)
		node.id, node.text = id, operators[id].text
		return true
	})
}

free_name :: proc(state: ^State, names: ..string) -> string {
	for name in names do if lookup(state.env[:], name) == nil do return name
	return names[len(names)-1]
}

Places :: struct { seen: ^map[string]int, state: ^State, line, offset, first: int, entry: []Binding, about: Idea }

from_text :: proc(p: ^Places, text: string, args: ..any) -> bool {
	p.about.text = fmt.aprintf(text, ..args)
	return add_idea(p.seen, clause_from(p.state, p.line, p.about.text), p.offset, p.first, p.state, p.entry, p.about)
}

// If it is only set right before the loop ends, then it is still the same where every round begins.
only_changes_at_the_end :: proc(body: ^ast.Stmt, name: string) -> bool {
	is_set, is_late := 0, 0
	sets :: proc(statement: ^ast.Stmt, name: string) -> bool {
		assign, is_assign := statement.derived_stmt.(^ast.Assign_Stmt)
		if is_assign do for left in assign.lhs do if plain_name(left) == name do return true
		return false
	}
	for node in nodes_in(body) {
		statements: []^ast.Stmt
		#partial switch n in node.derived {
		case ^ast.Assign_Stmt: is_set += int(sets(n, name))
		case ^ast.Block_Stmt: statements = n.stmts
		case ^ast.Case_Clause: statements = n.body
		}
		if len(statements) == 0 do continue
		#partial switch end in statements[len(statements)-1].derived_stmt {
		case ^ast.Return_Stmt:
		case ^ast.Branch_Stmt: if end.tok.kind != .Break do continue
		case: continue
		}
		for statement in statements do is_late += int(sets(statement, name))
	}
	return is_set > 0 && is_set == is_late
}

// Whether it is, that is an idea too, but only so that nothing else about this range is one.
is_always_empty :: proc(p: ^Places, range: string) -> int {
	low, _, high := strings.partition(range, "..")
	is_inside := high[0] == '='
	text := fmt.aprintf("%s %s %s", high[1:], "<" if is_inside else "<=", low)
	before := p.about
	p.about = {is_probe = true}
	from_text(p, "%s", text)
	p.about = before
	probe := clause_from(p.state, p.line, text)
	return p.seen[text_of_new_node(canonical(probe))] if probe != nil else 0
}

// If there is a pair somewhere, then it isn't in the part where the loop has looked already, or it is in the part that is left:
//	requires  exists i in 0..<len(a), j in 0..<len(a) :: i != j && a[i] + a[j] == sum
//	!(exists k in 0..<i, l in 0..<len(a) :: k != l && a[k] + a[l] == sum)
//	exists k in i..=j, l in i..=j :: k != l && v[k][0] + v[l][0] == sum
about_a_part :: proc(p: ^Places, clause: ^Ast_Node, numbers, slices: []Atom) {
	Names :: struct { from, to: []string, slice, other: string, is_inside: bool }
	variables := variables_of(clause)
	from, to := make([]string, len(variables)), make([]string, len(variables))
	whole := make([]string, len(variables))
	if len(variables) > 3 do return
	NAMES := [3][3]string{{"k", "m", "here"}, {"l", "o", "there"}, {"n", "p", "where"}}
	for variable, i in variables {
		if variable.type_name.name != IN_RANGE || len(variable.children) != 2 || has_node(last(clause), .Exists) || has_node(last(clause), .Forall) do return
		from[i], to[i] = variable.text, free_name(p.state, ..NAMES[i][:])
		whole[i] = fmt.aprintf("%s..%s%s", text_of_new_node(first(variable)), "=" if .Inclusive in variable.traversal_flags else "<", text_of_new_node(last(variable)))
	}
	places: [dynamic]Atom
	for is_changed in ([2]bool{true, false}) {
		count := 0
		for x in numbers do if x.is_changed == is_changed && x.node.type == .Ident && count < (4 if is_changed else 2) {
			append(&places, x)
			count += 1
		}
	}
	Ranges :: struct { text: []string, is_found: Maybe(bool) } // or both are possible
	ranges: [dynamic]Ranges
	add :: proc(ranges: ^[dynamic]Ranges, first, others: string, count: int, is_found: Maybe(bool) = nil) {
		text := make([]string, count)
		for &range, i in text do range = first if i == 0 else others
		append(ranges, Ranges{text, is_found})
	}
	count := len(variables)
	for x in places {
		if x.is_changed {
			before := fmt.aprintf("0..<%s", x.text)
			add(&ranges, before, before, count)
			if count > 1 {
				text := slice.clone(whole)
				text[0] = before
				append(&ranges, Ranges{text, false})
			}
		}
		for y in places do if x.text != y.text && (x.is_changed || y.is_changed) {
			for form in ([3]string{"%s..<%s", "%s..=%s", "%s + 1..<%s"}) {
				range := fmt.aprintf(form, x.text, y.text)
				if form != "%s + 1..<%s" || count == 1 do add(&ranges, range, range, count)
				else do add(&ranges, fmt.aprintf("%s..=%s", x.text, x.text), range, count, false)
			}
			if y.is_changed && count > 1 do add(&ranges, fmt.aprintf("%s..=%s", x.text, x.text), fmt.aprintf("0..<%s", y.text), count, false)
		}
	}
	names := Names{from = from, to = to}
	rename :: proc(names: ^Names, node: ^Ast_Node) -> bool {
		if node.type == .Index && names.slice != "" && first(node).type == .Ident && first(node).text == names.slice {
			node.children = slice.clone_to_dynamic([]^Ast_Node{make_node(.Ident, node.line, names.other), rewritten(last(node), names, rename)})
			if names.is_inside {
				whole := new_clone(node^)
				node.children = slice.clone_to_dynamic([]^Ast_Node{whole, make_node(.Int, node.line, "0")})
			}
			return true
		}
		if node.type != .Ident || node.id != .None do return false
		at := slice.linear_search(names.from, node.text) or_return
		node.text = names.to[at]
		return true
	}
	body := last(clause)
	all := conjuncts_of_node(first(body) if clause.type == .Forall else body)
	if len(all) < 2 * count do return
	write :: proc(p: ^Places, clause: ^Ast_Node, conditions: []^Ast_Node, ranges: []Ranges, names: ^Names) {
		texts: [dynamic]string
		for condition in conditions do append(&texts, strings.clone(text_of_new_node(rewritten(condition, names, rename))))
		says := strings.join(texts[:], " && ")
		if clause.type == .Forall {
			then := strings.clone(text_of_new_node(rewritten(last(last(clause)), names, rename)))
			says = then if len(texts) == 0 else fmt.aprintf("%s ==> %s", says, then)
		}
		for one in ranges {
			variables := make([]string, len(one.text))
			for &variable, i in variables do variable = fmt.aprintf("%s in %s", names.to[i], one.text[i])
			quantifier := fmt.aprintf("%s %s :: %s", "forall" if clause.type == .Forall else "exists", strings.join(variables, ", "), says)
			is_found, is_one := one.is_found.?
			for range, i in one.text[:min(len(one.text), 2)] do p.about.is_empty[i] = is_always_empty(p, range)
			defer p.about = {}
			if clause.type == .Forall || !is_one || is_found do from_text(p, "%s", quantifier)
			if clause.type == .Exists && (!is_one || !is_found) do from_text(p, "!(%s)", quantifier)
		}
	}
	conditions := all[2 * count:]
	write(p, clause, conditions, ranges[:], &names)
	// and about another slice, or the first number of what is in there
	for part in nodes_in(clause) do if part.type == .Index && first(part).type == .Ident && names.slice == "" do names.slice = first(part).text
	its := lookup(p.state.env[:], names.slice)
	if its == nil || its.value.kind != .Slice do return
	for other in slices do if other.text != names.slice {
		element := lookup(p.state.env[:], other.text).value.type.element
		names.other, names.is_inside = other.text, element.kind == .Array && element.element == its.value.type.element
		if names.is_inside || element == its.value.type.element do write(p, clause, conditions, ranges[:], &names)
	}
}

// A map mostly knows what the loop has seen: all of these are keys, and the value is where one was.
about_maps :: proc(p: ^Places, numbers, slices: []Atom) {
	k, key := free_name(p.state, "k", "m", "here"), free_name(p.state, "x", "key", "one")
	for binding, i in p.state.env do if binding.name != "" && binding.name[0] != '#' && lookup_position(p.state.env[:], binding.name) == i && is_map(binding.value) {
		for number in numbers do if number.is_changed && number.node.type == .Ident {
			from_text(p, "forall %s in %s :: 0 <= %s[%s] && %s[%s] < %s", key, binding.name, binding.name, key, binding.name, key, number.text)
			for a in slices {
				from_text(p, "forall %s in 0..<%s :: %s[%s] in %s", k, number.text, a.text, k, binding.name)
				from_text(p, "forall %s in %s :: 0 <= %s[%s] && %s[%s] < %s && %s[%s[%s]] == %s", key, binding.name, binding.name, key, binding.name, key, number.text, a.text, binding.name, key, key)
				from_text(p, "forall %s in 0..<%s :: %s[%s[%s]] == %s", k, number.text, binding.name, a.text, k, k)
			}
		}
	}
}

add_idea :: proc(seen: ^map[string]int, node: ^Ast_Node, offset, first: int, state: ^State, entry: []Binding, about := Idea{}) -> bool {
	known := &verifier.collected
	if node == nil || len(known.ideas) - first >= MOST_IDEAS do return false
	node := canonical(node)
	text := strings.clone(text_of_new_node(node))
	if text in seen do return false
	seen[text] = 0
	condition, ok := evaluate_candidate({clause = node}, state, entry)
	if !ok || condition == true_formula || condition == false_formula do return false
	new := about
	new.loop, new.node, new.text = offset, node, text if about.text == "" else about.text
	append(&known.ideas, new)
	seen[text] = len(known.ideas)
	return true
}

// In the same file, or in a clause of the theorem or of what it calls. All others fit to its variables only by chance, and there can be many.
preds_nearby :: proc(theorem: ^Theorem) -> map[^Pred]bool {
	add :: proc(found: ^map[^Pred]bool, node: ^Ast_Node) {
		for part in nodes_in(node) do for pred in part.meanings do if !found[pred] {
			found[pred] = true
			add(found, pred.body)
		}
	}
	found: map[^Pred]bool
	files := slice.to_dynamic([]^Source_File{source_of(line_of(theorem))})
	for clause in clauses_of(theorem) {
		add_once(&files, source_of(clause.line))
		add(&found, clause.prop)
	}
	for used in theorem.runs do for clause in clauses_of(used) do add(&found, clause.prop)
	for pred in verifier.preds do if slice.contains(files[:], source_of(pred.place.line)) do found[pred] = true
	return found
}

collect_ideas :: proc(loop: Loop, changes: Changes, state: ^State, entry: []Binding, invariants: []Clause) {
	known := &verifier.collected
	offset, line := loop.statement.pos.offset, loop.statement.pos.line
	for one in known.loops do if one.offset == offset do return
	was_quiet := be_quiet()
	defer end_quiet(was_quiet)
	seen: map[string]int // which one it is, counted from 1
	begin := len(known.ideas)
	one := Seen_Loop{offset = offset}
	if loop.condition != nil do one.condition = clause_from(state, line, code_of(loop.condition))
	written: [dynamic]^Ast_Node
	for clause in invariants do for part in conjuncts_of_node(clause.prop) do append(&written, canonical(part))
	one.written = written[:]

	numbers, slices: [dynamic]Atom
	for is_changed in ([2]bool{true, false}) do #reverse for binding, i in state.env {
		if binding.name == "" || binding.name[0] == '#' || lookup_position(state.env[:], binding.name) != i || binding.value.type == nil do continue
		if only_changes_at_the_end(loop.body, binding.name) do continue
		its_changed := changes.names[binding.name] || changes.elements[binding.name] || changes.lengths[binding.name] || changes.is_whole[binding.name] || binding.name == loop.index
		#partial switch binding.value.kind {
		case .Int, .Sized, .Unknown: if is_integer_type(binding.value.type) && its_changed == is_changed && len(numbers) < 9 do append(&numbers, Atom{make_node(.Ident, line, binding.name), binding.name, is_changed})
		case .Slice:
			if len(slices) < 4 && its_changed == is_changed do append(&slices, Atom{make_node(.Ident, line, binding.name), binding.name, is_changed})
			if changes.lengths[binding.name] == is_changed && len(numbers) < 9 {
				text := fmt.aprintf("len(%s)", binding.name)
				append(&numbers, Atom{clause_from(state, line, text), text, is_changed})
			}
		}
		if its_changed && is_changed do one.changed[binding.name] = true
	}
	names: [dynamic]string
	for x in numbers do if len(names) < NUMBERS_IN_SAMPLES && len(x.text) > 0 && x.text[0] != '#' do append(&names, x.text)
	one.numbers, one.state, one.entry, one.line = names[:], {env = slice.clone_to_dynamic(state.env[:]), path = state.path, labels = slice.clone_to_dynamic(state.labels[:])}, entry, line
	append(&known.loops, one)

	// What the clauses say, about other variables
	Swap :: struct { from: []string, to: []^Ast_Node }
	parts: [dynamic]^Ast_Node
	for type in ([3]Clause_Type{.Ensures, .Requires, .Assert}) do for clause in clauses_of(verifier.theorem) do if clause.type == type && clause.prop != nil && !clause.is_off && !says_disjoint(clause^) {
		for part in conjuncts_of_node(clause.prop) {
			append(&parts, part)
			if part.id == .Implies do append(&parts, ..conjuncts_of_node(last(part)))
		}
	}
	for other in one.written do append(&parts, other)
	name_of_its_result := name_of_result(verifier.theorem)
	for part in parts {
		leaves: [dynamic]string
		find_leaves :: proc(leaves: ^[dynamic]string, node, whole: ^Ast_Node, state: ^State, result: string) {
			is_leaf := node.type == .Func && node.text == "len" || node.type == .Ident && node.id == .None && !is_bound_in(whole, node.text)
			if is_leaf {
				text := strings.clone(text_of_new_node(node))
				binding := lookup(state.env[:], text)
				is_number := node.type == .Func || text == result || text == "result" || binding != nil && binding.value.type != nil && is_integer_type(binding.value.type)
				if is_number do add_once(leaves, text)
				return
			}
			for child in node.children do find_leaves(leaves, child, whole, state, result)
		}
		find_leaves(&leaves, part, part, state, name_of_its_result)
		if len(leaves) == 0 || len(leaves) > 4 do continue
		most := 7 if len(leaves) <= 2 else 5 if len(leaves) == 3 else 3
		total := 1
		for _ in leaves do total *= most + 1
		for number in 0..<total {
			swap: Swap
			from: [dynamic]string
			to: [dynamic]^Ast_Node
			rest, has_change := number, false
			for leaf in leaves {
				choice := rest % (most + 1)
				rest /= most + 1
				if choice == 0 do continue // it stays
				if choice > len(numbers) {
					has_change = false
					clear(&from)
					break
				}
				append(&from, leaf)
				append(&to, numbers[choice-1].node)
				has_change ||= numbers[choice-1].is_changed
			}
			if len(from) == 0 || !has_change do continue
			swap = {from[:], to[:]}
			changed := rewritten(part, &swap, proc(swap: ^Swap, node: ^Ast_Node) -> bool {
				if node.type != .Ident && !(node.type == .Func && node.text == "len") do return false
				i := slice.linear_search(swap.from, text_of_node(node)) or_return
				node^ = swap.to[i]^
				return true
			})
			add_idea(&seen, changed, offset, begin, state, entry)
		}
	}
	k, l := free_name(state, "k", "m", "here"), free_name(state, "l", "o", "there")
	p := Places{&seen, state, line, offset, begin, entry, {}}
	compare :: proc(p: ^Places, text, a, b: string) {
		p.about.group = len(verifier.collected.ideas) + 1
		for op in ([?]string{"==", "<", "<=", ">", ">=", "!="}) {
			p.about.op = op
			from_text(p, "%s%s %s %s", text, a, op, b)
		}
		p.about.group, p.about.op = 0, ""
	}
	for x, i in numbers do if x.is_changed {
		from_text(&p, "0 <= %s", x.text)
		for y, j in numbers do if i != j && !(y.is_changed && j < i) {
			compare(&p, "", x.text, y.text)
			from_text(&p, "%s == %s + 1", x.text, y.text)
			from_text(&p, "%s == %s + 1", y.text, x.text)
			for z, k in numbers do if k != i && k != j && j < k do from_text(&p, "%s == Zahl(%s) + %s", x.text, y.text, z.text)
		}
	}
	for part in parts do if part.type == .Exists || part.type == .Forall do about_a_part(&p, part, numbers[:], slices[:])
	about_maps(&p, numbers[:], slices[:])
	// What is defined in clauses, for all variables that fit: is_heap(h), x == fib(k)
	here, near := source_of(line_of(verifier.theorem)), preds_nearby(verifier.theorem)
	for pred in verifier.preds do if !pred.is_built_in && !pred.failed && near[pred] && source_of(pred.place.line).owner == here.owner {
		if len(pred.params) == 0 || len(pred.params) > MOST_PARAMETERS || len(pred.types) != len(pred.params) do continue
		// Most of them are only declared when the first clause uses them. If a type is generic then the evaluation shows what fits.
		types: [MOST_PARAMETERS]^Type
		result := named_type(pred.place, pred.result) or_continue
		for name, i in pred.types do if !name.is_procedure do types[i], _ = named_type(pred.place, name)
		fitting: [MOST_PARAMETERS][dynamic]Atom
		total := 1
		for type, i in types[:len(pred.params)] {
			for is_changed in ([2]bool{true, false}) do #reverse for binding, j in state.env {
				if binding.name == "" || binding.name[0] == '#' || lookup_position(state.env[:], binding.name) != j || binding.value.type == nil || one.changed[binding.name] != is_changed || len(fitting[i]) >= 6 do continue
				if type != nil do if _, fits := coerce(binding.value, type); !fits do continue
				append(&fitting[i], Atom{text = binding.name, is_changed = is_changed})
				if is_changed && lookup(verifier.entry, binding.name) != nil do append(&fitting[i], Atom{text = fmt.aprintf("old(%s)", binding.name)})
				if is_changed && type != nil && type.kind == .Int do append(&fitting[i], Atom{text = fmt.aprintf("%s + 1", binding.name), is_changed = true}, Atom{text = fmt.aprintf("%s - 1", binding.name), is_changed = true})
			}
			total *= len(fitting[i])
		}
		for number in 0..<min(total, MOST_WAYS_TO_CALL) {
			rest, has_change := number, false
			names := make([]string, len(pred.params), context.temp_allocator)
			for &name, i in names {
				atom := fitting[i][rest % len(fitting[i])]
				rest /= len(fitting[i])
				name = atom.text
				has_change ||= atom.is_changed
			}
			call := fmt.tprintf("%s(%s)", name_in_file(pred.name), strings.join(names, ", ", context.temp_allocator))
			if result.kind == .Bool && has_change do from_text(&p, call)
			if result.kind == .Int do for x in numbers do if x.is_changed && !slice.contains(names, x.text) do from_text(&p, "%s == %s", x.text, call)
		}
	}
	// A part of a slice
	Range :: struct { low, high: string, is_empty: int }
	for a in slices {
		length := fmt.aprintf("len(%s)", a.text)
		ranges: [dynamic]Range
		for x in numbers do if (x.is_changed || a.is_changed) && x.text != length {
			append(&ranges, Range{"0", x.text, 0}, Range{x.text, length, 0}, Range{fmt.aprintf("%s + 1", x.text), length, 0})
			for y in numbers do if y.text != x.text && y.text != length do append(&ranges, Range{y.text, x.text, 0}, Range{fmt.aprintf("%s + 1", y.text), x.text, 0})
		}
		append(&ranges, Range{"0", length, 0})
		for &range in ranges {
			range.is_empty = is_always_empty(&p, fmt.tprintf("%s..<%s", range.low, range.high))
		}
		for range in ranges {
			p.about = {is_empty = {range.is_empty, 0}}
			from_text(&p, "is_sorted(%s, %s, %s)", a.text, range.low, range.high)
			terms: [dynamic]string
			for x in numbers do append(&terms, x.text)
			for b in slices do for x in numbers do if x.node.type == .Ident do append(&terms, fmt.aprintf("%s[%s]", b.text, x.text), fmt.aprintf("%s[%s - 1]", b.text, x.text))
			append(&terms, "0")
			for term in terms do compare(&p, fmt.tprintf("forall %s in %s..<%s :: ", k, range.low, range.high), fmt.tprintf("%s[%s]", a.text, k), term)
			for b in slices do for other in ranges do if other.low == range.high || range.low == "0" && other.high == length && other.low != "0" {
				p.about = {is_empty = {range.is_empty, other.is_empty}}
				for op in ([2]string{"<=", ">="}) do from_text(&p, "forall %s in %s..<%s, %s in %s..<%s :: %s[%s] %s %s[%s]", k, range.low, range.high, l, other.low, other.high, a.text, k, op, b.text, l)
			}
		}
	}
}

// The same thoughts as in read_term(), but about the clause as it is written.
read_node :: proc(r: ^Reader, node: ^Ast_Node, changed: map[string]bool, parent, child: int) {
	if len(r.tokens) >= r.most do return
	OPERATORS :: 32
	#assert(OPERATORS + len(Node_Id) <= learning.KINDS)
	here := len(r.tokens)
	token := learning.Token{kind = u8(OPERATORS + int(node.id)) if node.id != .None else u8(1 + int(node.type)), parent = u8(parent), child = u8(min(child, learning.CHILDREN - 1))}
	#partial switch node.type {
	case .Int:
		token.number = u8(2 if node.text == "0" else 3 if node.text == "1" else 1)
	case .Ident, .Func, .Field, .Var:
		if node.id == .None && node.text != "" {
			if node.text not_in r.words do r.words[node.text] = u8(min(len(r.words) + 1, learning.NAMES - 1))
			token.name = r.words[node.text]
			token.number = 6 if changed[node.text] else 7
		}
	}
	append(&r.tokens, token)
	if node.type == .Var do return
	for part, i in node.children do read_node(r, part, changed, here, i)
}

// The idea, and then what is around it: why the loop goes on, the other invariants, and what is promised and required
tokens_of_idea :: proc(idea: Idea, loop: Seen_Loop, without: int) -> []learning.Token {
	r := Reader{most = learning.MOST_TOKENS / 3}
	begin :: proc(r: ^Reader, region: u8, most: int) -> int {
		r.most = most
		if len(r.tokens) >= most do return 0
		append(&r.tokens, learning.Token{kind = 0, type = region})
		return len(r.tokens) - 1
	}
	append(&r.tokens, learning.Token{kind = 0, type = 1})
	read_node(&r, idea.node, loop.changed, 0, 0)
	if at := begin(&r, 2, learning.MOST_TOKENS / 2); loop.condition != nil do read_node(&r, loop.condition, loop.changed, at, 0)
	for type in ([2]Clause_Type{.Ensures, .Requires}) {
		at := begin(&r, 3 if type == .Ensures else 5, learning.MOST_TOKENS * 7 / 8 if type == .Ensures else learning.MOST_TOKENS)
		for clause in clauses_with(type) do if !says_disjoint(clause) do read_node(&r, clause.prop, loop.changed, at, 0)
		if type == .Ensures {
			at = begin(&r, 4, learning.MOST_TOKENS)
			for other, i in loop.written do if i != without do read_node(&r, other, loop.changed, at, 0)
		}
	}
	return r.tokens[:]
}

// Executes the theorem again, from the beginning
execute_again :: proc() -> bool {
	verifier.checks, verifier.candidates, verifier.endings, verifier.jump_targets = {}, {}, {}, {}
	verifier.ending, verifier.measure, verifier.eventual, verifier.loops = nil, nil, nil, 0
	position := position_in_log()
	defer take_messages(position)
	return execute_procedure()
}

// Collects all ideas and leaves the ones that no run has broken.
Told_Ideas :: struct {
	is_true: []bool,
	runs: int,
	samples: [][][NUMBERS_IN_SAMPLES]i64,
	why_not: string,
}

find_ideas :: proc() -> bool {
	theorem := verifier.theorem
	verifier.helper = {} // its numbers for the checks are the ones from before
	verifier.collected = {is_collecting = true}
	execute_again()
	known := &verifier.collected
	known.is_collecting = false
	if len(known.ideas) == 0 do return no_ideas("there is nothing to make them of")
	process, pipe := start_process()
	if process == 0 {
		runs := run_library(theorem)
		encoded, error := cbor.marshal(Told_Ideas{runs.ideas, runs.runs, runs.samples, runs.why_not})
		if error == nil do write_all(pipe, encoded)
		end_now()
	}
	received: [dynamic]byte
	for read_more(pipe, &received) {}
	close_pipe(pipe)
	end_of(process)
	told: Told_Ideas
	if cbor.unmarshal(received[:], &told) != nil do return no_ideas("a run crashed")
	if len(told.is_true) != len(known.ideas) do return no_ideas(told.why_not)
	no_ideas :: proc(why: string) -> bool {
		if options.attempts do log_line("  %s: no ideas for invariants, %s", verifier.theorem.name, why)
		return false
	}
	is_true := told.is_true
	known.runs = told.runs
	left: [dynamic]Idea
	// What the loop only changes at its end is always the same where a round begins. One equation says that, and nothing else about it is needed.
	idle: map[int][dynamic]string
	for loop, i in known.loops do for name, column in loop.numbers do if loop.changed[name] && len(told.samples[i]) > 1 {
		is_same := true
		for row in told.samples[i] do is_same &&= row[column] == told.samples[i][0][column]
		if is_same {
			if loop.offset not_in idle do idle[loop.offset] = {}
			append(&idle[loop.offset], name)
		}
	}
	is_idle :: proc(idea: Idea, names: []string) -> bool {
		for node in nodes_in(idea.node) do if node.type == .Ident && slice.contains(names, node.text) do return true
		return false
	}
	SAYS_MORE := [?][2]string{{"==", "<="}, {"==", ">="}, {"<", "<="}, {"<", "!="}, {">", ">="}, {">", "!="}}
	for idea, i in known.ideas do if is_true[i] && !idea.is_probe && !is_idle(idea, idle[idea.loop][:]) && !(idea.is_empty[0] > 0 && is_true[idea.is_empty[0] - 1]) && !(idea.is_empty[1] > 0 && is_true[idea.is_empty[1] - 1]) {
		is_needless := false
		if idea.group > 0 do for other, j in known.ideas[idea.group-1:min(idea.group + 5, len(known.ideas))] do if other.group == idea.group && is_true[idea.group - 1 + j] {
			is_needless ||= slice.contains(SAYS_MORE[:], [2]string{other.op, idea.op})
		}
		if !is_needless do append(&left, idea)
	}
	known.ideas = left
	was_quiet := be_quiet()
	for &loop, i in known.loops do for text in equations(loop.numbers, told.samples[i]) {
		node := clause_from(&loop.state, loop.line, text)
		if node == nil do continue
		if _, ok := evaluate_candidate({clause = node}, &loop.state, loop.entry); ok do append(&known.ideas, Idea{loop = loop.offset, node = node, text = text, is_equation = true})
	}
	end_quiet(was_quiet)
	return len(known.ideas) > 0 || no_ideas(fmt.tprintf("none is true in all %d runs", told.runs))
}

loop_of_idea :: proc(idea: Idea) -> Seen_Loop {
	for loop in verifier.collected.loops do if loop.offset == idea.loop do return loop
	return {}
}

// 'failure' is where the log about the failure begins.
prove_with_ideas :: proc(work: ^time.Duration) -> bool {
	start := time.tick_now()
	begin := position_in_log()
	if !find_ideas() do return false
	known := &verifier.collected
	for &idea in known.ideas {
		begin_scratch()
		idea.tokens = tokens_of_idea(idea, loop_of_idea(idea), -1)
		idea.score = outputs_of(&learned.for_ideas, idea.tokens)[IS_WRITTEN] if learned != nil else -f32(len(idea.text))
		idea.family = family_of(idea)
	}
	slice.stable_sort_by(known.ideas[:], proc(a, b: Idea) -> bool { return a.score > b.score })
	if options.attempts {
		log_line("  %s, %v: %d ideas for invariants are true in all %d runs, the best ones:", verifier.theorem.name, show_time(time.tick_since(start)), len(known.ideas), known.runs)
		for idea in best_ideas(IDEAS_AT_ONCE) do log_line("    %.2f  %s", idea.score, idea.text)
	}
	work^ += time.tick_since(start)
	about := take_messages(begin)
	is_proved := prove_with(best_ideas(IDEAS_AT_ONCE), work)
	rest := take_messages(begin)
	add_messages(log_entry, about)
	if is_proved do add_messages(log_entry, rest)
	if is_proved && !options.fewer_invariants && !options.invariants do tell(.Found, line_of(verifier.theorem), verifier.theorem.name, "the invariants that nobody has written, -show:invariants shows them")
	return is_proved
}

// What a loop does in its runs says which invariants it could have.
may_learn_from_runs :: proc(theorem: ^Theorem) -> bool { return len(find_loops(theorem.lit.body)) > 0 && why_not_run(theorem) == "" }

try_ideas :: proc(states: []Check_State, work: ^time.Duration) -> bool {
	verifier.asks_for_ideas, verifier.has_tried_ideas = false, true
	before, theorem := verifier^, verifier.theorem^
	own_storage(verifier, Verifier)
	own_storage(verifier.theorem, Theorem)
	verifier.is_proved_with_ideas = prove_with_unsaid(work)
	if !verifier.is_proved_with_ideas && may_learn_from_runs(verifier.theorem) {
		runs := runs_like_examples(verifier.theorem, states, try_runs(verifier.theorem))
		verifier.is_proved_with_ideas = len(runs.broken) == 0 && prove_with_ideas(work)
	}
	if verifier.is_proved_with_ideas do return true
	runs, runs_job, has_tried_examples := verifier.runs, verifier.runs_job, verifier.has_tried_examples // these are about the code, whatever has been tried
	verifier^, verifier.theorem^ = before, theorem
	verifier.runs, verifier.runs_job, verifier.has_tried_examples = runs, runs_job, has_tried_examples
	return false
}

// If a second for every strategy isn't enough then an invariant is missing, most of the time. So a copy of this process looks for one, and
// here the longer attempts go on. The first one with a proof becomes the theorem, and the other one ends.
Rival :: struct {
	is_there: bool,
	process: Process, // 0 in the copy
	from, to: Pipe,
	work: time.Duration, // until it was started
}

start_rival :: proc(work: time.Duration) -> (is_copy: bool) {
	verifier.asks_for_ideas, verifier.has_tried_ideas = false, true
	from, to := make_pipe()
	process, pipe := start_process()
	if process != 0 {
		close_pipe(from)
		verifier.rival = {true, process, pipe, to, work}
		return false
	}
	close_pipe(to)
	if verifier.runs_job.process != 0 { // the original waits for it. If both read from its pipe then nobody gets everything
		close_pipe(verifier.runs_job.pipe)
		verifier.runs_job = {}
	}
	verifier.rival = {true, 0, from, pipe, work}
	return true
}

// Something has come from the other one: that it has a proof, or its end.
hear_rival :: proc() -> (has_proof: bool) {
	received: [dynamic]byte
	if verifier.rival.process == 0 do is_interrupted = true
	else if read_more(verifier.rival.from, &received) do return true
	else do stop_rival()
	return false
}

win :: proc(work: ^time.Duration) {
	write_all(verifier.rival.to, {PROVED})
	received: [dynamic]byte
	for len(received) < size_of(time.Duration) && read_more(verifier.rival.from, &received) {}
	if len(received) < size_of(time.Duration) do end_now() // the original has a proof too
	work^ += (^time.Duration)(raw_data(received))^
	verifier.rival, started_by = {}, 0 // the original ends now
}

give_way :: proc(work: time.Duration) -> ! {
	work := work - verifier.rival.work
	write_all(verifier.rival.to, slice.bytes_from_ptr(&work, size_of(work)))
	end_now()
}

wait_for_rival :: proc(work: time.Duration) {
	for verifier.rival.process != 0 do if wait_for({verifier.rival.from}, 200)[0] && hear_rival() do give_way(work)
}

// It sees that its pipe is closed, or ends right away if it is busy.
stop_rival :: proc() {
	rival := verifier.rival
	if rival.process == 0 do return
	close_pipe(rival.to)
	if !wait_for({rival.from}, 200)[0] do end_process(rival.process)
	close_pipe(rival.from)
	end_of(rival.process)
	verifier.rival = {}
}

// The best ones of each loop, and all of its equations
best_ideas :: proc(most: int) -> []Idea {
	chosen: [dynamic]Idea
	for loop in verifier.collected.loops {
		count := 0
		families: map[u64]int
		for idea in verifier.collected.ideas do if idea.loop == loop.offset && (count < most && families[idea.family] < MOST_OF_A_FAMILY || idea.is_equation) {
			append(&chosen, idea)
			families[idea.family] += 1
			if !idea.is_equation do count += 1
		}
	}
	return chosen[:]
}

prove_with :: proc(ideas: []Idea, work: ^time.Duration) -> bool {
	verifier.collected.chosen = ideas
	verifier.theorem.how = {}
	return execute_again() && prove_checks(true, work)
}
