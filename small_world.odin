package main

import "core:encoding/cbor"
import "core:fmt"
import "core:time"
import "z3"

/*
With a forall and a recursive pred Z3 hardly ever finds an example. But most mistakes already happen with a few elements. So as soon as a
check needs a long time a second process executes the theorem in a small world, as in Alloy: no slice has more than SMALL_LENGTH elements,
an int in there has one digit or is near the limits, and a forall about a range is written out. That there is no example in there says
nothing about the real one.
*/

SMALL_LENGTH :: 6
MOST_SMALL_INSTANCES :: 20_000

Asked_Check :: struct {
	line: int,
	goal: Goal,
}

Small_World :: struct {
	questions: []Asked_Check,
	invariants: []string,
	number: int,
}

Small_Answer :: struct {
	examples: []string,
	number: int, // of the question
	time: time.Duration,
}

Helper :: struct {
	to, from: Pipe,
	asked: []int,
	asked_at: time.Tick,
	number: int,
	received: [dynamic]byte,
}

// It is started before the theorem is executed, so nothing from the real world is in it, and it waits until there is a question.
start_helper :: proc(job: Theorem_Job) {
	questions, to := make_pipe()
	process, pipe := start_process()
	if process != 0 {
		close_pipe(questions)
		verifier.helper = {to = to, from = pipe}
		return
	}
	close_pipe(to)
	close_pipe(job.pipe)
	verifier.is_small = true
	log_to(add_log_entry())
	Executed :: struct {
		checks: [dynamic]Check,
		candidates: [dynamic]Candidate,
		entry: []Binding,
		is_ready: bool,
	}
	usual: Executed
	received: [dynamic]byte
	for is_first := true; ; is_first = false {
		world: Small_World
		for !take_message(&received, &world) do if !read_more(questions, &received) do end_now()
		if is_first {
			token := take_token(true)
			if token == nil do end_now()
			verifier.deadline = time.tick_add(time.tick_now(), LONG_MILLISECONDS * time.Millisecond)
			usual.is_ready = execute_theorem(job) && !verifier.needs_bits
			usual.checks, usual.candidates, usual.entry = verifier.checks, verifier.candidates, verifier.entry
			give_token(token)
		}
		answer := Small_Answer{examples = make([]string, len(world.questions)), number = world.number}
		if usual.is_ready {
			verifier.checks, verifier.candidates, verifier.entry = usual.checks, usual.candidates, usual.entry
			find_small_examples(world, &answer)
		}
		send_message(pipe, answer)
	}
}

send_message :: proc(pipe: Pipe, message: $T) {
	encoded, error := cbor.marshal(message)
	if error != nil do return
	length := u32(len(encoded))
	write_all(pipe, (cast(^[4]byte)&length)[:])
	write_all(pipe, encoded)
}

take_message :: proc(received: ^[dynamic]byte, message: ^$T) -> bool {
	if len(received) < 4 do return false
	length := int((cast(^u32)raw_data(received^))^)
	if len(received) < 4 + length do return false
	error := cbor.unmarshal(received[4:4+length], message)
	remove_range(received, 0, 4 + length)
	return error == nil
}

ask_helper :: proc(states: []Check_State, positions: []int, is_end: bool) {
	questions: [dynamic]Asked_Check
	invariants: [dynamic]string
	asked: [dynamic]int
	search: for position in positions {
		state, check := &states[position], verifier.checks[position]
		if .Proved in state.flags || state.example != "" || .Was_Asked in state.flags || check.is_about_requires || check.candidate > 0 do continue
		if (.Gives_Up in state.flags) if is_end else (state.work < MILLISECONDS_BEFORE_EXAMPLES * time.Millisecond) do continue
		state.flags += {.Was_Asked}
		for other in questions do if other.line == check.line && is_same_goal(other.goal, check.goal) do continue search
		append(&questions, Asked_Check{check.line, check.goal})
		append(&asked, position)
	}
	if len(asked) == 0 do return
	for candidate in verifier.candidates do if candidate.is_used do append(&invariants, name_of_candidate(candidate))
	verifier.helper.asked, verifier.helper.asked_at = asked[:], time.tick_now()
	verifier.helper.number += 1
	send_message(verifier.helper.to, Small_World{number = verifier.helper.number, questions = questions[:], invariants = invariants[:]})
}

take_examples :: proc(states: []Check_State, work: ^time.Duration) -> (found: bool) {
	helper := &verifier.helper
	if !read_more(helper.from, &helper.received) do helper^ = {}
	answer: Small_Answer
	if !take_message(&helper.received, &answer) do return
	work^ += answer.time
	if answer.number != helper.number do return // it is about others that nobody waits for anymore
	for position, i in helper.asked do if state := &states[position]; answer.examples[i] != "" && .Proved not_in state.flags && state.example == "" {
		state.flags += {.Decided, .Small}
		state.example = answer.examples[i]
		found = true
	}
	helper.asked = nil
	return
}

name_of_candidate :: proc(candidate: Candidate) -> string { return fmt.aprintf("%d %s", candidate.line, candidate.text) }

find_small_examples :: proc(world: Small_World, answer: ^Small_Answer) {
	for &candidate in verifier.candidates {
		candidate.is_used = false
		for name in world.invariants do candidate.is_used ||= name == name_of_candidate(candidate)
	}
	for question, i in world.questions do if answer.examples[i] == "" {
		positions: [dynamic]int
		for check, j in verifier.checks do if check.line == question.line && is_same_goal(check.goal, question.goal) && check.candidate == 0 do append(&positions, j)
		if len(positions) == 0 do continue
		// Small numbers are easier to read, so they come first. The large ones are for what can overflow.
		usual, tried := verifier.checks, [dynamic]Check{}
		for is_large in ([2]bool{false, true}) do for position in positions {
			check := usual[position]
			if is_large && len(calculations_in({check})) == 0 do continue
			check.path = and(check.path, has_large_numbers() if is_large else not(has_large_numbers()))
			append(&tried, check)
		}
		verifier.checks = tried
		defer verifier.checks = usual
		states, all := make([]Check_State, len(tried)), make([]int, len(tried))
		for &position, j in all do position = j
		decide(states, all, .Quick, &answer.time)
		for state in states do if state.example != "" && answer.examples[i] == "" do answer.examples[i] = state.example
	}
}

has_large_numbers :: proc() -> Term { return z3.mk_const(z3_context, symbol("has large numbers"), z3.mk_bool_sort(z3_context)) }

is_small_or_large :: proc(element: Term) -> Term {
	limits := limits_of(type_int)
	is_large := or(is_between(element, {limits.low, limits.low + 9}), is_between(element, {limits.high - 9, limits.high}))
	return or(is_between(element, {-9, 9}), and(has_large_numbers(), is_large))
}

// Without the right instances of the facts about them Z3 takes something for a permutation that isn't one. So in the small world the built
// in predicates are written out.
count_in_small_world :: proc(type: ^Type, elements, element, from, to: Term) -> Term {
	count := int_const(0)
	for i in i64(-1)..=SMALL_LENGTH {
		index := int_const(i)
		is_one := and(and(at_most(from, index), less(index, to)), same_elements(type, element_at(elements, index), element))
		count = add(count, if_then_else(is_one, int_const(1), int_const(0)))
	}
	return count
}

same_elements :: proc(type: ^Type, a, b: Term) -> Term {
	same, ok := binary(.Cmp_Eq, as_int(Value{type = type, ast = a}), as_int(Value{type = type, ast = b}))
	return same.ast if ok else equal(a, b)
}

is_permutation_in_small_world :: proc(type: ^Type, x, y, from, to, length: Term) -> Term {
	all := true_formula
	for i in i64(0)..<SMALL_LENGTH {
		index := int_const(i)
		element := element_at(x, index)
		is_inside := and(at_most(from, index), less(index, to))
		same_count := equal(count_in_small_world(type, x, element, from, to), count_in_small_world(type, y, element, from, to))
		all = and(all, implies(less(index, length), if_then_else(is_inside, same_count, same_elements(type, element, element_at(y, index)))))
	}
	return all
}

is_swapped_in_small_world :: proc(type: ^Type, x, y, i, j, length: Term) -> Term {
	all := and(same_elements(type, element_at(x, i), element_at(y, j)), same_elements(type, element_at(x, j), element_at(y, i)))
	for k in i64(0)..<SMALL_LENGTH {
		index := int_const(k)
		is_other := and(less(index, length), and(not(equal(index, i)), not(equal(index, j))))
		all = and(all, implies(is_other, same_elements(type, element_at(x, index), element_at(y, index))))
	}
	return all
}

// The range has to be in the small world too. Inside of a pred it can't be said, because it depends on the arguments.
evaluate_in_small_world :: proc(node, body_node: ^Ast_Node, scope: ^Scope) -> (value: Value, ok: bool) {
	variable := first(node)
	range := [2]Value{evaluate_node(variable.children[0], scope) or_return, evaluate_node(last(variable), scope) or_return}
	if range[0].kind != .Int || range[1].kind != .Int do return {}, clause_error(variable, "the range of '%s' doesn't go from an int to an int", variable.text)
	if verifier.instances > MOST_SMALL_INSTANCES do return
	if low, high, are_known := both_known(range[0].ast, range[1].ast); are_known && high - low <= MOST_VALUES {
		return expand_quantifier(node, body_node, scope, low, high if .Inclusive in variable.traversal_flags else high - 1)
	}
	if scope.pred == nil do append(&verifier.marks, or(less(range[1].ast, range[0].ast), and(at_most(int_const(-1), range[0].ast), at_most(range[1].ast, int_const(SMALL_LENGTH)))))
	return expand_quantifier(node, body_node, scope, -1, SMALL_LENGTH, &range)
}
