package main

import "core:fmt"
import "core:reflect"
import "core:slice"
import "core:strings"
import "core:time"

/*
Every guess at an invariant comes from a schema, and every attempt at a proof from a strategy. Is each of them worth its time?

	1prover -audit:strategies test        counts what each of them has achieved, and proves again without it what has used it
	1prover -disable:cut-off,ordered      does without some of them. What is proved then is still right, but there may be less of it

To add a schema, give it a name and a meaning here and write a procedure that sets g.schema to it and guesses, for the
table GUESSES in guesses.odin.
*/

Schema :: enum u8 {
	None,
	Clause, Clause_Up_To, Clause_In_Range, Clause_In_Recursion, Clause_After_First,
	Quantifier_So_Far, Returned_So_Far, One_More_Round, Requires_For_Rest,
	Outer_Invariant, Rest_Unchanged, One_Way, In_Step, Not_Faster, Multiple, Ordered, Condition, Same_Factor, Ghost_Sum,
	Passed, Cut_Off, Both_Ends, Kept_Element, Counted, Written,
	Same_Answer, Right_For_Rest, Same_Difference, Call_So_Far, In_Progress, Taken_Apart, Rest_Of_List, Rest_Of_Set,
	Idea,
}

@(rodata)
MEANINGS := [Schema]string{
	.None                    = "",
	.Clause                  = "a part of the clauses, as it is",
	.Clause_Up_To            = "a part of the clauses, for what the loop has done so far",
	.Clause_In_Range         = "the same with shorter ranges in it",
	.Clause_In_Recursion     = "the same in the calls of a pred",
	.Clause_After_First      = "the same, or it is still the first round",
	.Quantifier_So_Far       = "a forall or an exists of an ensures is true so far, or false, or a variable says which",
	.Returned_So_Far         = "what the ensures says about the result, for the variable that is returned",
	.One_More_Round          = "in a loop inside of another one: what is true for the outer one after this round",
	.Requires_For_Rest       = "a part of the requires, for what is left",
	.Outer_Invariant         = "in a loop inside of another one: what an invariant of the outer one says",
	.Rest_Unchanged          = "a[k] is what it was, where the loop hasn't been",
	.One_Way                 = "x is never less than before the loop, or never greater",
	.In_Step                 = "x changes like i",
	.Not_Faster              = "x changes by at most c times as much as i",
	.Multiple                = "x % c == 0, if c is what is added to it",
	.Ordered                 = "x <= y",
	.Condition               = "x <= n, for every comparison in the condition",
	.Same_Factor             = "x * b == y * a, if a is added to x and b to y",
	.Ghost_Sum               = "a ghost and another number together stay the same, or change like i",
	.Passed                  = "for a[i] < x do i += 1: it is true for all that i has passed",
	.Cut_Off                 = "if a[m] < x do low = m + 1: it is true for all that is cut off",
	.Both_Ends               = "what is left is between two indices that come closer to each other",
	.Kept_Element            = "x := a[f] before the loop, and it is still there",
	.Counted                 = "if a[i] == x do n += 1: n is how many there are so far",
	.Written                 = "a[i] = f(i): it is f(k) for all k so far",
	.Same_Answer             = "f(a, b) stays what it was, if the ensures is result == f(a, b)",
	.Right_For_Rest          = "what the ensures says about the result for the rest is also right for all of it",
	.Same_Difference         = "what two calls differ by stays the same",
	.Call_So_Far             = "x == f(i), for a pred of the clauses",
	.In_Progress             = "a call of a pred with what is in the variables now",
	.Taken_Apart             = "x and what f says about the rest of a list make what f says about all of it",
	.Rest_Of_List            = "the same with an index",
	.Rest_Of_Set             = "what is left of a tree or a list of nodes is one too",
	.Idea                    = "an invariant that was put together from the code, see ideas.odin",
}

switched_off: bit_set[Schema]
strategies_off: bit_set[Strategy]
// For 'make wrong': without examples everything is tried that could prove something wrong, and without lemmas no wrong one above helps with it.
without_examples, without_lemmas: bool

Schema_Count :: struct {
	guessed, kept, needed: u16,
}

Strategy_Count :: struct {
	tried, proved, alone: u32,
	time: time.Duration,
}

strategy_counts: [Strategy]Strategy_Count // of the theorem that this process proves

name_of_schema :: proc(value: $E) -> string { return strings.to_kebab_case(reflect.enum_string(value)) or_else "" }

disable :: proc(names: string) {
	known: [dynamic]string
	append(&known, "examples", "auto-lemmas", "invariant-retry", "learned-order")
	for schema in Schema do if schema != .None do append(&known, name_of_schema(schema))
	for strategy in Strategy do append(&known, name_of_schema(strategy))
	names := names
	for part in strings.split_iterator(&names, ",") {
		name := strings.trim_space(part)
		is_known := true
		switch name {
		case "examples": strategies_off, without_examples = strategies_off + {.Small_Examples, .Examples_With_Facts}, true
		case "lemmas", "auto-lemmas": without_lemmas = true
		case "invariant-retry": options.no_ideas = true
		case "learned-order": options.untrained = true
		case: is_known = false
		}
		for schema in Schema do if schema != .None && name_of_schema(schema) == name do switched_off, is_known = switched_off + {schema}, true
		for strategy in Strategy do if name_of_schema(strategy) == name do strategies_off, is_known = strategies_off + {strategy}, true
		if !is_known do input_error(fmt.aprintf("-disable: there is no '%s'%s. -help:disable lists them", name, did_you_mean(name, known[:])))
	}
}

list_of_schemas :: proc() -> string {
	b: strings.Builder
	for schema in Schema do if schema != .None do fmt.sbprintfln(&b, "  %-24s %s", name_of_schema(schema), MEANINGS[schema])
	fmt.sbprint(&b, "strategies:")
	for strategy in Strategy do fmt.sbprintf(&b, " %s", name_of_schema(strategy))
	fmt.sbprint(&b, "\nand examples: then nothing is given up because an input breaks it, so everything is tried that could prove it")
	fmt.sbprint(&b, "\nand auto-lemmas: then only those are used that a 'use' names")
	return strings.to_string(b)
}

// What of the guesses for this theorem was right, and what did its proof need?
count_schemas :: proc(work: ^time.Duration) -> (counts: [Schema]Schema_Count) {
	has_used := false
	for candidate in verifier.candidates do has_used ||= candidate.is_used && candidate.clause != nil
	if !has_used do return // proved without any of them
	is_needed := needed_candidates(work)
	for candidate, i in verifier.candidates do if candidate.clause != nil {
		count := &counts[candidate.schema]
		count.guessed += 1
		count.kept += u16(candidate.is_used)
		count.needed += u16(is_needed[i])
	}
	return
}

find_useful_schemas :: proc(at_once: int) {
	Total :: struct {
		using count: [3]int, // guessed, kept, needed
		theorems: int,
		lost: [dynamic]string,
	}
	@(static) totals: [Schema]Total
	jobs: [dynamic]Theorem_Job
	strategies: [Strategy]Strategy_Count
	for pkg in packages do for theorem in pkg.verifier.all {
		for count, strategy in theorem.strategies {
			strategies[strategy].tried += count.tried
			strategies[strategy].proved += count.proved
			strategies[strategy].alone += count.alone
			strategies[strategy].time += count.time
		}
		for count, schema in theorem.schemas {
			totals[schema].count += {int(count.guessed), int(count.kept), int(count.needed)}
			totals[schema].theorems += int(count.needed > 0)
			if count.needed == 0 || !is_worth_a_try(theorem) do continue
			job := quick_job(theorem)
			job.switched_off = {schema}
			append(&jobs, job)
		}
	}
	begin_entry()
	run_theorem_jobs(&jobs, at_once, proc(jobs: ^[dynamic]Theorem_Job, job: Theorem_Job) {
		for schema in job.switched_off do if !is_proved_as_before(job) do append(&totals[schema].lost, job.theorem.name)
	})
	log_line("\n%-24s %8s %7s %7s %6s  %s", "schema", "guessed", "right", "needed", "lost", "without it a quick attempt doesn't prove")
	order: [dynamic]Schema
	for schema in Schema do if schema != .None do append(&order, schema)
	slice.stable_sort_by(order[:], proc(a, b: Schema) -> bool { return len(totals[a].lost) > len(totals[b].lost) || len(totals[a].lost) == len(totals[b].lost) && totals[a].count[2] > totals[b].count[2] })
	unused: [dynamic]string
	for schema in order {
		total := totals[schema]
		if total.count[0] == 0 {
			append(&unused, name_of_schema(schema))
			continue
		}
		log_line("%-24s %8d %7d %7d %6d  %s", name_of_schema(schema), total.count[0], total.count[1], total.count[2], len(total.lost), some_of(total.lost[:]) if len(total.lost) > 0 else MEANINGS[schema])
	}
	if len(unused) > 0 do log_line("no guesses here: %s", strings.join(unused[:], ", "))
	log_line("\n%-24s %8s %7s %7s %10s", "strategy", "tried", "proved", "alone", "time")
	for count, strategy in strategies do if count.tried > 0 do log_line("%-24s %8d %7d %7d %10s", name_of_schema(strategy), count.tried, count.proved, count.alone, show_time(count.time))
	log_line("proved alone: another strategy has tried the same before, without an answer")
}
