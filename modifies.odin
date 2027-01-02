package main

import "core:fmt"
import "core:slice"
import "core:strings"

/*
WHAT A PROCEDURE MAY WRITE

	modifies a[i], b[lo:hi], account.balance, node.next, m[key]

These are the places at the beginning, whatever i is later. With such a clause every write that somebody outside could see has to be at one of
them, also through another name, in a part or in what is called, and also if the old value comes back later. So everything else is what it was:
a caller knows that, and so does every loop in there without an invariant.

Without the clause nobody looks, and a caller only knows which parameters are written at all.
*/

Region :: struct {
	column: string, // of the heap, see heap.odin, or else it is in a variable
	variable: int, // where that is in the environment
	path: []Step,
	low, high: Term, // only these elements of what is at the path, or nil for all of it
}

in_place :: proc(place: Place) -> Region { return {variable = place.variable, path = place.path} }

is_in_same :: proc(a, b: Region) -> bool { return a.column == b.column && (a.column != "" || a.variable == b.variable) }

says_what_it_writes :: proc(theorem: ^Theorem) -> bool { for clause in theorem.spec.clauses do if clause.type == .Modifies do return true; return false }

regions_of :: proc(theorem: ^Theorem, scope: ^Scope) -> (regions: []Region, ok: bool) {
	found: [dynamic]Region
	for clause in theorem.spec.clauses do if clause.type == .Modifies do for node in clause.prop.children {
		region, is_written := region_of(node, scope) or_return
		if is_written do append(&found, region)
	}
	return found[:], true
}

// Not written is a parameter that the code never changes, so there is nothing to look at.
region_of :: proc(node: ^Ast_Node, scope: ^Scope) -> (region: Region, is_written, ok: bool) {
	wrong :: proc(node: ^Ast_Node) -> (region: Region, is_written, ok: bool) {
		return {}, false, clause_error(node, "'%s' isn't a place that a caller can see: a parameter, and maybe .field, [i] or [from:to] after it", text_of_node(node))
	}
	#partial switch node.type {
	case .Ident:
		for param, i in scope.theorem.params do if param.name == node.text {
			is_changed := scope.theorem.changed[param.name]
			if !is_changed && param.type.kind != .Slice && param.type.kind != .Pointer do break
			return {variable = i}, is_changed, true
		}
		return wrong(node)
	case .Behind: return region_of(first(node), scope)
	case .Field, .Index, .Part:
	case: return wrong(node)
	}
	ends :: proc(node: ^Ast_Node, length: Term, scope: ^Scope) -> (low, high: Term, ok: bool) {
		low, high = int_const(0), length
		for end, i in ([2]^Term{&low, &high}) do if node.children[i+1].type != .None {
			value := evaluate_node(node.children[i+1], scope) or_return
			if value.kind == .Sized do value = to_zahl(value)
			if value.kind != .Int do return nil, nil, clause_error(node.children[i+1], "expected an integer")
			end^ = value.ast
		}
		return low, high, true
	}
	if len(verifier.heap_columns) > 0 {
		if node.type == .Field && !heap_slice_name(node.text) {
			owner := evaluate_node(first(node), scope) or_return
			if heap_pointer(owner.type) {
				if heap_member(owner, node.text) == nil do return wrong(node)
				return {column = strings.clone(heap_column(owner.record, node.text)), path = slice.clone([]Step{{index = heap_address(owner)}})}, true, true
			}
		} else if span, found := heap_span_in_clause(first(node), scope); found {
			owner := evaluate_node(first(first(node)), scope) or_return
			region.column = strings.clone(heap_column(owner.record, "#cells"))
			if node.type == .Part {
				low, high := ends(node, span.len, scope) or_return
				region.low, region.high = heap_slot(span, low), heap_slot(span, high)
			} else {
				index := evaluate_node(last(node), scope) or_return
				if index.kind != .Int do return wrong(node)
				region.path = slice.clone([]Step{{index = heap_slot(span, index.ast)}})
			}
			return region, true, true
		}
	}
	region, is_written = region_of(first(node), scope) or_return
	if !is_written do return
	if region.low != nil do return wrong(node)
	whole := value_of_target(scope.env[region.variable].value, region.path)
	at :: proc(region: ^Region, step: Step) { region.path = slice.concatenate([][]Step{region.path, {step}}) }
	#partial switch node.type {
	case .Field:
		if i, one := component_named(whole.type, node.text); one {
			at(&region, {index = int_const(i64(i))})
			return region, true, true
		}
		if whole.kind != .Record do return wrong(node)
		if owner := promoted_by(whole.record, node.text); owner >= 0 {
			at(&region, {field = owner})
			whole = get_field(whole, owner)
		}
		field := find_field(whole.record, node.text) if has_fields(whole.type) else -1
		if field < 0 do return wrong(node)
		at(&region, {field = field})
	case .Index:
		index := evaluate_node(last(node), scope) or_return
		if is_map(whole) {
			key, fits := as_key(index, whole.type)
			if !fits do return wrong(node)
			at(&region, {is_key = true, index = key})
			break
		}
		if index.kind == .Sized do index = to_zahl(index)
		position, is_position := index.ast, index.kind == .Int
		if whole.kind == .Array do position, is_position = position_in(whole.type, index)
		if whole.kind != .Slice && whole.kind != .Array || !is_position do return wrong(node)
		at(&region, {index = position})
	case .Part:
		if whole.kind != .Slice && whole.kind != .Array do return wrong(node)
		region.low, region.high = ends(node, as_slice(whole).len, scope) or_return
	}
	return region, true, true
}

// An element of a parameter is an element of what the caller gave for it, and that can begin somewhere in a slice.
as_seen_by_caller :: proc(region: Region, place: Place) -> Region {
	region := region
	region.variable = place.variable
	if place.low != nil {
		if len(region.path) > 0 {
			region.path = slice.clone(region.path)
			region.path[0].index = simplified(add(place.low, region.path[0].index))
		} else if region.low != nil do region.low, region.high = simplified(add(place.low, region.low)), simplified(add(place.low, region.high))
	}
	region.path = slice.concatenate([][]Step{place.path, region.path})
	return region
}

// Without a modifies the callee can write everywhere in what it gets.
all_of_argument :: proc(place: Place, value: Value, is_resized: bool) -> Region {
	region := in_place(place)
	if value.kind == .Slice && !is_resized {
		region.low = place.low if place.low != nil else int_const(0)
		region.high = simplified(add(region.low, value.len))
	}
	return region
}

must_be_allowed :: proc(state: ^State, written: Region, line: int) {
	theorem := verifier.theorem
	if !verifier.has_regions || written.column == "" && (written.variable >= len(theorem.params) || !theorem.changed[theorem.params[written.variable].name]) do return
	path, nothing := written.path, false_formula
	if written.low != nil {
		cell := fresh_constant("cell", int_sort)
		path = slice.concatenate([][]Step{path, {{index = cell}}})
		nothing = not(and(at_most(written.low, cell), less(cell, written.high)))
	}
	allowed := nothing
	search: for region in verifier.regions do if is_in_same(region, written) && len(path) >= len(region.path) + int(region.low != nil) {
		is_this := true_formula
		for step, i in region.path {
			other := path[i]
			if (step.index == nil) != (other.index == nil) || step.is_key != other.is_key || step.index == nil && step.field != other.field do continue search
			if step.index != nil do is_this = and(is_this, equal(step.index, other.index))
		}
		if region.low != nil {
			index := path[len(region.path)].index
			if index == nil do continue
			is_this = and(is_this, and(at_most(region.low, index), less(index, region.high)))
		}
		allowed = or(allowed, is_this)
	}
	if written.column != "" && len(path) > 0 && theorem.changed_ghosts[next_name(written.column)] do if next := next_node_of(verifier.entry, written.column); next != nil {
		allowed = or(allowed, at_most(next, path[0].index)) // a new node
	}
	must_be_true(state, simplified(allowed), line, {kind = .Write, clause = all_that_it_writes(theorem)})
}

all_that_it_writes :: proc(theorem: ^Theorem) -> string {
	texts: [dynamic]string
	for clause in theorem.spec.clauses do if clause.type == .Modifies do append(&texts, strings.trim_space(strings.trim_prefix(clause.text, "modifies")))
	return fmt.aprintf("modifies %s", strings.join(texts[:], ", "))
}

// What is there if somebody may have written to these places, and to nothing else
after_writes :: proc(state: ^State, before: Value, at: Region, regions: []Region, name: string) -> Value {
	after := before
	for region in regions do if is_in_same(region, at) {
		there := value_of_target(after, region.path)
		if depth := len(region.path); depth > 0 && region.path[depth-1].is_key { // and maybe it was deleted
			whole := value_of_target(after, region.path[:depth-1])
			key, stays := region.path[depth-1].index, fresh_constant("stays", bool_sort)
			with, without := with_key(whole, key, fresh_real(state, name, there.type)), without_key(whole, key)
			after = with_change(after, region.path[:depth-1], {type = whole.type, ast = if_then_else(stays, with.ast, without.ast)})
			continue
		}
		if region.low == nil {
			after = with_change(after, region.path, fresh_real(state, name, there.type, there.len if len(region.path) == 0 else nil))
			continue
		}
		part := as_slice(there)
		new := fresh(state, name, part.type, part.len)
		verifier.has_frames = true
		assume_same_outside(state, new.ast, part.ast, region.low, region.high)
		after = with_change(after, region.path, {type = there.type, ast = new.ast, len = there.len})
	}
	return after
}

// The other places are still what they were at the beginning of the procedure, however often a loop has written to these.
outside_of_regions :: proc(state: ^State, binding: Binding, position: int, is_resized: bool) -> (value: Value, ok: bool) {
	if !verifier.has_regions || is_resized do return
	if binding.ghost_type != nil {
		before := find_ghost(verifier.entry, binding.name)
		if before == nil || !strings.has_prefix(binding.name, "#heap.") || is_heap_number(binding.name) do return
		value = after_writes(state, before.value, {column = binding.name}, verifier.regions, binding.name)
		if verifier.theorem.changed_ghosts[next_name(binding.name)] do value = or_of_new_node(state, binding, value, next_node_of(verifier.entry, binding.name))
		return value, true
	}
	if position >= len(verifier.theorem.params) || !verifier.theorem.changed[binding.name] do return
	return after_writes(state, verifier.entry[position].value, {variable = position}, verifier.regions, binding.name), true
}

// For a run: everything else is the same at the end. A run doesn't see it if the old value came back, so it never says that all is well.
clauses_about_the_rest :: proc(theorem: ^Theorem) -> []^Ast_Node {
	found: [dynamic]^Ast_Node
	if !says_what_it_writes(theorem) do return nil
	params: for param in theorem.params do if theorem.changed[param.name] {
		cell := "cell"
		for other in theorem.params do if other.name == cell do cell = fmt.aprintf("%s_", cell)
		allowed: [dynamic]string
		fields: map[string]bool
		for clause in theorem.spec.clauses do if clause.type == .Modifies do for node in clause.prop.children {
			inner := node
			for inner.type != .Ident && len(inner.children) > 0 && first(inner).type != .Ident && first(inner).type != .Behind do inner = first(inner)
			base := first(inner) if len(inner.children) > 0 else inner
			if base.type == .Behind do base = first(base)
			if base.text != param.name do continue
			text :: proc(node: ^Ast_Node) -> string { return text_of_node(node) }
			#partial switch inner.type {
			case .Field: fields[inner.text] = true
			case .Index: append(&allowed, fmt.tprintf("%s == old(%s)", cell, text(inner.children[1])))
			case .Part:
				low := "0" if inner.children[1].type == .None else fmt.tprintf("old(%s)", text(inner.children[1]))
				high := fmt.tprintf("len(%s)", param.name) if inner.children[2].type == .None else fmt.tprintf("old(%s)", text(inner.children[2]))
				append(&allowed, fmt.tprintf("%s <= %s && %s < %s", low, cell, cell, high))
			case: continue params
			}
		}
		add :: proc(found: ^[dynamic]^Ast_Node, theorem: ^Theorem, text: string) { if node := clause_from(&State{}, line_of(theorem), text); node != nil do append(found, node) }
		if param.type.kind == .Slice && !theorem.resized[param.name] {
			append(&allowed, fmt.tprintf("%s[%s] == old(%s)[%s]", param.name, cell, param.name, cell))
			add(&found, theorem, fmt.tprintf("forall %s in 0..<len(%s) :: %s", cell, param.name, strings.join(allowed[:], " || ")))
		} else if param.type.kind == .Record && len(allowed) == 0 && !is_map_type(param.type) {
			for field in param.type.record.fields do if !fields[field.name] && !strings.contains(field.name, "#") && field.type.kind != .Slice {
				add(&found, theorem, fmt.tprintf("%s.%s == old(%s.%s)", param.name, field.name, param.name, field.name))
			}
		}
	}
	return found[:]
}
