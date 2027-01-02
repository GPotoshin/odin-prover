package main

import "z3"

import "core:fmt"
import "core:slice"
import "core:strings"

/*
What 1prover knows about the slices x and y, and doesn't have to be proved:

	is_permutation(x, y)        the same elements, each one as many times, in any order
	is_permutation(x, y, l, u)  the same for the elements from l to u - 1, all others are equal
	is_swapped(x, y, i, j)      equal, except that the elements i and j are swapped
	count_equal(x, e, l, u)     how many of the elements from l to u - 1 are equal to e
	with_element(x, i, e)       x with e at i
	is_disjoint(x, y)           they don't overlap, only in a requires

A fact is used for all values with which the terms in its :pattern already appear somewhere.
*/

Known_Facts :: struct {
	facts: [dynamic]^Facts,
	uses_count, is_counting, has_copies, has_frames, has_order_in_parts, clause_has_facts, requires_facts: bool,
}

Facts :: struct {
	elem: ^Type,
	is_permutation: ^z3.Func_Decl, // (x, y, begin, l, u, end), and a[i:j] is a with begin = i and end = j
	is_swapped: ^z3.Func_Decl, // (x, y, begin, i, j, end)
	count_equal: ^z3.Func_Decl, // (x, e, l, u)
	asserts: []Term,
	text: string,
}

// "linked" is the same as is_permutation, but only the facts below know about it. The ones about single elements are only used for an
// is_permutation from a clause, or they would give each other new elements forever.
FACTS :: `
(declare-fun linked (Arr Arr Int Int Int Int) Bool)
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int)) (!
	(= (is_permutation x y b l u n) (linked x y b l u n))
	:pattern ((is_permutation x y b l u n)))))

; the same elements at the same places
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int)) (!
	(=> (and (<= b l) (<= u n) (forall ((k Int)) (=> (and (<= b k) (< k n)) (= (select x k) (select y k)))))
		(is_permutation x y b l u n))
	:pattern ((is_permutation x y b l u n)))))

; the other way around, one after another, and with a larger range
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int)) (!
	(=> (linked x y b l u n) (linked y x b l u n))
	:pattern ((linked x y b l u n)))))
(assert (forall ((x Arr) (y Arr) (z Arr) (b Int) (l Int) (u Int) (n Int)) (!
	(=> (and (linked x y b l u n) (linked y z b l u n)) (linked x z b l u n))
	:pattern ((linked x y b l u n) (linked y z b l u n)))))
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int) (v Arr) (w Arr) (b2 Int) (l2 Int) (u2 Int) (n2 Int)) (!
	(=> (and (linked x y b l u n) (<= b b2 l2 l) (<= u u2 n2 n)) (linked x y b2 l2 u2 n2))
	:pattern ((is_permutation x y b l u n) (is_permutation v w b2 l2 u2 n2)))))

; outside of the range nothing changes
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int) (k Int)) (!
	(=> (and (is_permutation x y b l u n) (<= b k) (< k n) (or (< k l) (>= k u))) (= (select x k) (select y k)))
	:pattern ((is_permutation x y b l u n) (select y k)) :weight 6)))

; The weight ends it when an element comes from a place whose element comes from another place, and so on.
; inside of it every element of y comes from its own place in x, and every element of x goes to its own place in y
(declare-fun origin (Arr Arr Int Int Int Int) Int)
(declare-fun target (Arr Arr Int Int Int Int) Int)
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int) (k Int)) (!
	(=> (and (is_permutation x y b l u n) (<= l k) (< k u))
		(and (<= l (origin x y l u n k)) (< (origin x y l u n k) u)
			(= (select y k) (select x (origin x y l u n k)))
			(= (target x y l u n (origin x y l u n k)) k)))
	:pattern ((is_permutation x y b l u n) (select y k)) :weight 6)))
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int) (k Int)) (!
	(=> (and (is_permutation x y b l u n) (<= l k) (< k u))
		(and (<= l (target x y l u n k)) (< (target x y l u n k) u)
			(= (select x k) (select y (target x y l u n k)))
			(= (origin x y l u n (target x y l u n k)) k)))
	:pattern ((is_permutation x y b l u n) (select x k)) :weight 6)))

; two elements are swapped
(assert (forall ((x Arr) (i Int) (j Int) (p Elem) (q Elem) (v Arr) (w Arr) (b Int) (l Int) (u Int) (n Int)) (!
	(=> (and (<= l i) (< i u) (<= l j) (< j u) (= p (select x j)) (= q (select x i)))
		(linked x (store (store x i p) j q) b l u n))
	:pattern ((store (store x i p) j q) (is_permutation v w b l u n)))))
(assert (forall ((x Arr) (y Arr) (b Int) (i Int) (j Int) (n Int)) (!
	(= (is_swapped x y b i j n)
		(and (= (select x i) (select y j)) (= (select x j) (select y i))
			(forall ((k Int)) (=> (and (<= b k) (< k n) (not (= k i)) (not (= k j))) (= (select x k) (select y k))))))
	:pattern ((is_swapped x y b i j n)))))
(assert (forall ((x Arr) (y Arr) (b Int) (i Int) (j Int) (n Int) (v Arr) (w Arr) (l Int) (u Int)) (!
	(=> (and (is_swapped x y b i j n) (<= b l i) (< i u) (<= l j) (< j u) (<= u n)) (linked x y b l u n))
	:pattern ((is_swapped x y b i j n) (is_permutation v w b l u n)))))
`

COPY_FACTS :: `
(assert (forall ((x Arr) (i Int) (j Int) (m Int) (p Int) (e Elem) (v Arr) (w Arr) (b Int) (l Int) (u Int) (n Int)) (!
	(=> (and (<= 0 m) (<= l i) (<= l j) (<= (+ i m) u) (<= (+ j m) u)
			(or (and (= i (+ j 1)) (= p j) (= e (select x (+ j m)))) (and (= j (+ i 1)) (= p (+ i m)) (= e (select x i)))))
		(linked x (store (copied x x i j m) p e) b l u n))
	:pattern ((store (copied x x i j m) p e) (is_permutation v w b l u n)))))
`

// Who says 'modifies a[l:u]' and is_permutation(old(a), a) has only changed the order in there.
FRAME_FACTS :: `
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int) (l2 Int) (u2 Int)) (!
	(=> (and (changed y x l2 u2) (<= b l l2) (<= u2 u n))
		(and (=> (is_permutation x y b l u n) (is_permutation x y b l2 u2 n)) (=> (is_permutation y x b l u n) (is_permutation y x b l2 u2 n))))
	:pattern ((changed y x l2 u2) (is_permutation x y b l u n))
	:pattern ((changed y x l2 u2) (is_permutation y x b l u n)))))
`

// What is about a[b:n] is also about a larger part, if there is nothing else that is different.
PART_FACTS :: `
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int) (v Arr) (w Arr) (b2 Int) (l2 Int) (u2 Int) (n2 Int)) (!
	(=> (and (or (< b2 b) (< n n2)) (linked x y b l u n) (<= b2 l2 l) (<= u u2 n2)
			(forall ((k Int)) (=> (and (<= b2 k) (< k n2) (or (< k b) (>= k n))) (= (select x k) (select y k)))))
		(linked x y b2 l2 u2 n2))
	:pattern ((is_permutation x y b l u n) (is_permutation v w b2 l2 u2 n2)))))
`

COUNT_FACTS :: `
; equal from l to u - 1, by itself so that it is only looked at once and not for every e
(declare-fun same (Arr Arr Int Int) Bool)
(assert (forall ((x Arr) (y Arr) (l Int) (u Int)) (!
	(=> (forall ((k Int)) (=> (and (<= l k) (< k u)) (= (select x k) (select y k)))) (same x y l u))
	:pattern ((same x y l u)))))

(assert (forall ((x Arr) (e Elem) (l Int) (u Int)) (!
	(and (>= (count_equal x e l u) 0) (=> (>= l u) (= (count_equal x e l u) 0)) (=> (<= l u) (<= (count_equal x e l u) (- u l))))
	:pattern ((count_equal x e l u)))))

; one element more at either end, the others are the same
(assert (forall ((x Arr) (y Arr) (e Elem) (l Int) (u Int) (w Int)) (!
	(=> (and (= w (+ u 1)) (<= l u) (same x y l u))
		(= (count_equal y e l w) (+ (count_equal x e l u) (ite (= (select y u) e) 1 0))))
	:pattern ((count_equal x e l u) (count_equal y e l w)))))
(assert (forall ((x Arr) (y Arr) (e Elem) (l Int) (m Int) (u Int)) (!
	(=> (and (= l (+ m 1)) (<= l u) (same x y l u))
		(= (count_equal y e m u) (+ (count_equal x e l u) (ite (= (select y m) e) 1 0))))
	:pattern ((count_equal x e l u) (count_equal y e m u)))))

; Where a clause counts up to u + 1, how many there are up to u is worth a look too.
(declare-fun one_more (Int Int) Bool)
(assert (forall ((x Arr) (e Elem) (l Int) (u Int) (w Int)) (!
	(=> (and (one_more u w) (= w (+ u 1)) (<= l u)) (= (count_equal x e l w) (+ (count_equal x e l u) (ite (= (select x u) e) 1 0))))
	:pattern ((count_equal x e l w) (one_more u w)))))

; one element is set
(assert (forall ((x Arr) (i Int) (v Elem) (e Elem) (l Int) (u Int)) (!
	(=> (and (<= l i) (< i u))
		(= (+ (count_equal (store x i v) e l u) (ite (= (select x i) e) 1 0)) (+ (count_equal x e l u) (ite (= v e) 1 0))))
	:pattern ((count_equal (store x i v) e l u)))))

; the same elements
(assert (forall ((x Arr) (y Arr) (e Elem) (l Int) (u Int)) (!
	(=> (same x y l u) (= (count_equal x e l u) (count_equal y e l u)))
	:pattern ((count_equal x e l u) (count_equal y e l u)))))

; two parts
(assert (forall ((x Arr) (e Elem) (l Int) (m Int) (u Int)) (!
	(=> (<= l m u) (= (count_equal x e l u) (+ (count_equal x e l m) (count_equal x e m u))))
	:pattern ((count_equal x e l m) (count_equal x e l u))
	:pattern ((count_equal x e l m) (count_equal x e m u)))))

; a permutation is the same as equal counts of everything that x has, y has no space left for anything else
(assert (forall ((x Arr) (y Arr) (b Int) (l Int) (u Int) (n Int)) (!
	(=> (and (<= b l) (<= u n)
			(forall ((k Int)) (=> (and (<= b k) (< k n) (or (< k l) (>= k u))) (= (select x k) (select y k))))
			(forall ((k Int)) (=> (and (<= l k) (< k u)) (= (count_equal x (select x k) l u) (count_equal y (select x k) l u)))))
		(is_permutation x y b l u n))
	:pattern ((is_permutation x y b l u n)))))
(assert (forall ((x Arr) (y Arr) (e Elem) (b Int) (l Int) (u Int) (n Int)) (!
	(=> (is_permutation x y b l u n) (= (count_equal x e l u) (count_equal y e l u)))
	:pattern ((is_permutation x y b l u n) (count_equal x e l u))
	:pattern ((is_permutation x y b l u n) (count_equal y e l u)))))
`

facts_about :: proc(elem: ^Type) -> ^Facts {
	verifier.clause_has_facts = true
	for facts in verifier.facts do if facts.elem == elem do return facts
	facts := new(Facts)
	facts.elem = elem
	append(&verifier.facts, facts)
	ctx := z3_context
	number, truth := z3.mk_int_sort(ctx), z3.mk_bool_sort(ctx)
	elem_sort := sort_of(elem)
	array := z3.mk_array_sort(ctx, number, elem_sort)
	declare :: proc(name: string, domain: []^z3.Sort, range: ^z3.Sort) -> ^z3.Func_Decl {
		symbol := symbol(fmt.tprintf("%s_%d", name, len(verifier.facts)))
		return z3.mk_func_decl(z3_context, symbol, u32(len(domain)), raw_data(domain), range)
	}
	facts.is_permutation = declare("is_permutation", {array, array, number, number, number, number}, truth)
	facts.is_swapped = declare("is_swapped", {array, array, number, number, number, number}, truth)
	facts.count_equal = declare("count_equal", {array, elem_sort, number, number}, number)
	return facts
}

finish_facts :: proc() {
	verifier.is_counting = verifier.uses_count
	finish_strings()
	limit_sizes()
	if verifier.number_decl != nil do for index in verifier.indices do append(&verifier.marks, apply(verifier.number_decl, index))
}

// The first one that counts something can be a lemma, and that is only looked at when it is needed. The other attempts don't have to know
// about it.
asserts_about :: proc(facts: ^Facts, has_lemmas: bool) -> []Term {
	text := fmt.ctprintf("%s%s%s%s%s", FACTS, COUNT_FACTS if verifier.is_counting || has_lemmas && verifier.uses_count else "", COPY_FACTS if verifier.has_copies else "", FRAME_FACTS if verifier.has_frames else "", PART_FACTS if verifier.has_order_in_parts else "")
	if facts.asserts != nil && facts.text == string(text) do return facts.asserts
	facts.text = strings.clone_from(text)
	elem_sort := sort_of(facts.elem)
	sorts := [2]^z3.Sort{elem_sort, z3.mk_array_sort(z3_context, int_sort, elem_sort)}
	sort_names := [2]^z3.Symbol{symbol("Elem"), symbol("Arr")}
	decls := slice.to_dynamic([]^z3.Func_Decl{facts.is_permutation, facts.is_swapped, facts.count_equal})
	decl_names := slice.to_dynamic([]^z3.Symbol{symbol("is_permutation"), symbol("is_swapped"), symbol("count_equal")})
	if verifier.has_copies || verifier.has_frames {
		parts := part_functions(sorts[1])
		append(&decls, parts.copied, parts.changed)
		append(&decl_names, symbol("copied"), symbol("changed"))
	}
	parsed := z3.parse_smtlib2_string(z3_context, text, 2, &sort_names[0], &sorts[0], u32(len(decls)), &decl_names[0], &decls[0])
	if code := z3.get_error_code(z3_context); code != 0 do fmt.panicf("the built in facts are broken: %s", z3.get_error_msg(z3_context, code))
	z3.ast_vector_inc_ref(z3_context, parsed)
	facts.asserts = make([]Term, z3.ast_vector_size(z3_context, parsed))
	for &a, i in facts.asserts do a = z3.ast_vector_get(z3_context, parsed, u32(i))
	return facts.asserts
}

// The functions that only exist in clauses. known is false if it isn't one of them.
evaluate_built_in :: proc(node: ^Ast_Node, scope: ^Scope) -> (value: Value, known, ok: bool) {
	// Mathematical floor. The result has no machine width and rounds toward
	// negative infinity, including for negative non-integral operands.
	if node.text == "floor_zahl" {
		if len(node.children) != 1 do return {}, true, clause_error(node, "'floor_zahl' takes one Real")
		x, valid := evaluate_node(first(node), scope)
		if !valid do return {}, true, false
		if x.type != type_real && x.type != type_written do return {}, true, clause_error(node, "'floor_zahl' needs an exact Real")
		return {type = type_int, ast = z3.mk_real2int(z3_context, x.ast), unbounded = true}, true, true
	}
	Signature :: struct {
		name: string,
		types: []Kind,
	}
	signatures := [?]Signature{
		{"is_permutation", {.Slice, .Slice}},
		{"is_permutation", {.Slice, .Slice, .Int, .Int}},
		{"is_swapped", {.Slice, .Slice, .Int, .Int}},
		{"count_equal", {.Slice, .Nil, .Int, .Int}},
		{"with_element", {.Slice, .Int, .Nil}},
	}
	if node.text == "is_disjoint" && len(node.children) > 1 {
		all, parts := true_formula, make([]Value, len(node.children))
		for &part, i in parts {
			part, ok = evaluate_node(node.children[i], scope)
			if !ok do return {}, true, false
			for other in parts[:i] {
				if part.kind != .Slice && other.kind != .Slice do return {}, true, clause_error(node, "one of two has to be a slice in '%s'", text_of_node(node))
				all = and(all, is_apart_from(scope.known, part, other) if part.kind == .Slice else is_apart_from(scope.known, other, part))
			}
		}
		return bool_value(all), true, true
	}
	if node.text == "is_pure" && len(node.children) == 1 {
		procedure, is_right := evaluate_node(first(node), scope)
		if !is_right do return {}, true, false
		if procedure.type == nil || procedure.kind != .Procedure do return {}, true, clause_error(node, "'is_pure' needs a procedure")
		return bool_value(is_pure(procedure)), true, true
	}
	for signature in signatures {
		if node.text != signature.name || len(node.children) != len(signature.types) do continue
		args := make([]Value, len(node.children))
		asts := make([]Term, len(node.children))
		for &a, i in args {
			evaluated, arg_ok := evaluate_node(node.children[i], scope)
			if !arg_ok do return {}, true, false
			expected := signature.types[i]
			if expected == .Slice && evaluated.kind == .Map {
				// A recursive pred only knows the elements of a slice, and its length if it needs that.
				length := lookup(scope.env, length_name(node.children[i].text))
				if length == nil && strings.has_prefix(node.text, "is_") do return {}, true, clause_error(node.children[i], "nothing is known about the length of '%s' here", text_of_node(node.children[i]))
				evaluated = {type = unique_type({kind = .Slice, element = evaluated.type.element}), ast = evaluated.ast, len = length.value.ast if length != nil else nil}
			}
			matches := evaluated.kind == expected
			if expected == .Nil do evaluated, matches = coerce(evaluated, args[0].type.element)
			if expected == .Slice && i > 0 do matches = evaluated.type == args[0].type
			if !matches {
				clause_error(node.children[i], "parameter %d of '%s' has the wrong type", i + 1, node.text)
				return {}, true, false
			}
			a = evaluated
			asts[i] = a.ast
		}
		x := args[0]
		switch node.text {
		case "with_element":
			x.ast = with_element(x.ast, asts[1], stored(x.type.element, args[2]))
			return x, true, true
		case "count_equal":
			if verifier.is_small {
				value = int_value(count_in_small_world(args[0].type.element, asts[0], asts[1], asts[2], asts[3]))
				value.unbounded = true
				return value, true, true
			}
			verifier.uses_count = true
			if len(scope.bound) == 0 && is_operation(asts[3], z3.OP_ADD) {
				numbers := [2]^z3.Sort{int_sort, int_sort}
				append(&verifier.marks, apply(z3.mk_func_decl(z3_context, symbol("one_more"), 2, &numbers[0], bool_sort), simplified(sub(asts[3], int_const(1))), asts[3]))
			}
			value = int_value(z3.mk_app(z3_context, facts_about(x.type.element).count_equal, 4, raw_data(asts)))
			value.unbounded = true
			return value, true, true
		}
		from, to := int_const(0), x.len
		if len(args) == 4 do from, to = asts[2], asts[3]
		if verifier.is_small {
			exactly := is_swapped_in_small_world(x.type.element, asts[0], asts[1], from, to, x.len) if node.text == "is_swapped" else is_permutation_in_small_world(x.type.element, asts[0], asts[1], from, to, x.len)
			return bool_value(and(equal(x.len, args[1].len), exactly)), true, true
		}
		begin := int_const(0)
		if whole, other := without_low(asts[0]), without_low(asts[1]); whole.low == other.low do asts[0], asts[1], begin = whole.elements, other.elements, whole.low
		verifier.has_order_in_parts ||= begin != int_const(0)
		all := [6]Term{asts[0], asts[1], begin, moved_by(begin, from), moved_by(begin, to), moved_by(begin, x.len)}
		facts := facts_about(x.type.element)
		app := z3.mk_app(z3_context, facts.is_swapped if node.text == "is_swapped" else facts.is_permutation, 6, &all[0])
		return bool_value(and(equal(x.len, args[1].len), app)), true, true
	}
	return
}

new_name_of :: proc(name: string) -> string {
	switch name {
	case "permut":   return "is_permutation"
	case "exchange": return "is_swapped"
	case "disjoint": return "is_disjoint"
	case "count":    return "count_equal"
	case "set":      return "with_element"
	}
	return ""
}
