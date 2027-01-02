# Tasks

Keep this list for open work. Add your name when you take a task and remove it when the relevant proofs pass, the false controls stay unproved, the Odin examples run and `make checks` passes. See [GUIDE.md](GUIDE.md) for the workflow. In a shared checkout, reread a file before editing it and preserve other changes.

## Correctness and self-verification

1. **Check types before proof search.** Resolve calls, conversions and overloads once per specialization. Check unused definitions and both arms of conditionals. Make symbolic execution and generated Odin examples consume the same decisions. Extend the [type checks](checks/guards/static_types/types.1prover) with unused bodies, untaken branches and cached results. Follow the [migration order](ARCHITECTURE.md#migration-order).
2. **Share memory in generated inputs.** A replay evaluates `is_disjoint` on the actual ranges now ([tests](test/language/one_range/one_range.odin)), but [`ff_fill`](running/support.odin) gives every slice memory of its own. Overlapping parameters are refused before the proof, so this only costs examples. Slices in records and a write through a copied header are the cases to generate.

## Odin support

- Support [`any` and type assertions](playground/break_features/other/main.odin), including reassignment to a different dynamic type. Keep the false tag checks as controls.
- `&node.left` as a `^^Node`. Pointers to variables and parameters [work](test/language/pointers_to_pointers/pointers_to_pointers.odin).
- Nodes of their own in a run: where a clause is about tagged nodes the message still says "the example generator does not construct aliased heaps". Trees without sharing would already help.
- That `thread_tree` makes what [`threaded`](test/language/heap_nodes/threads/threads.odin) says. Its last write gives a node the thread that was still open, and then the pred is true with another last thread. That needs a lemma about two heaps, and a lemma can't say `old`.
- The loops of `insert_fixup` and `erase_fixup` in the [red-black tree with colors](test/language/heap_nodes/red_black_colors/red_black_colors.odin) are proved "if it terminates". What gets smaller is the number of nodes above, and no clause can count them yet.
- `x = f(a) if c else g(a)`, where `f` and `g` change something. The message says so.
- A `visits` for preds that read a field of something that could be `nil`, or have a `forall`, a `let` or a `switch` in them. An `exists` is fine. The message says which of them it is.
- Values that are refused today, each with a message: a `typeid` that is only known when the program runs (also `T == int` in code), `[^]T`, `#soa`, `#simd`, quaternions, `context`, `free` of a shared node, `new` of a node with a slice in it.
- Calls of a procedure that returns a part of its parameter. Inside of the procedure it works, see [arrays](test/wrong/language/arrays/arrays.odin).
- A range loop up to the largest value of a sized type, like `for i in 0..=255` with a `u8`. Odin makes 256 rounds, so the counter has to leave its type. [sized_loops](test/language/sized_loops/sized_loops.odin) has what works.
- Package variables that hold a procedure, a pointer that is written through, or a slice that somebody else has too.

## Blaise

`python3 -B playground/blaise/check.py all` proves 41 of the 61 procedures of the [Blaise checkout](playground/blaise/FRICTIONS.md): nearly all of the emitter, the tokenizer, and `next`, `expect` and `allow`. The [five strict contracts](playground/blaise/blaise.1prover) are the controls. What is left:

- **A number with 20 digits** breaks `assert(ok)` in `const_decl`, `var_decl` and `factor`. That is a mistake in Blaise, so they can't be proved as they are.
- **`gen.pc`.** Every emitter needs `gen.pc < 1 << 31`, and nothing in Blaise limits it. So `term`, `expression` and `condition` ([open.1prover](playground/blaise/pending/open.1prover)) can't promise it to each other. Either Blaise checks it in one place, or the emitters get along without it.
- `declare`, `procedure_body` and `statement` change fields behind a `^Procedure` or a `^Label` that has no heap tag.
- `default_fatalf` takes `..any`. `gen_begin_label` assigns to a field of a node with another type. `create_imports` returns a part of a package variable. `main` needs `os.args`, and `compile` a contract for `os.read_entire_file`.
- The endian writes under `put_i32` are trusted, because they go through a pointer to another type.

## Rectangle proofs

The diagnostics and the limits are done: `cauchy_has_limit` is an axiom that only counts for who uses it ([limits](test/language/types/limits/limits.1prover)). Keep `combine_totals`. What is left is mathematics:

- Derive the [Cauchy partitions](playground/rectangles/cauchy.1prover) and strip cancellation from complex differentiability. [Existence](playground/rectangles/existence.1prover) now covers continuous edges and [bounds](playground/rectangles/bounds.1prover) covers shrinking squares.
- Prove the uniform remainder estimate in [has_primitive](playground/rectangles/fundamental.1prover) for logarithm and angle branches. Identify the branch expressions with the certified integrals of the principal parts. The general residue theorem still needs holomorphic cancellation and the small-circle identity. See the [source map](playground/rectangles/COVERAGE.md).

## Proof language and trust

- Trace a clause through symbolic execution and the [solver query](solver.odin). Identify facts from the caller, proved lemmas and assumptions. Independently replay one transformation and reject a changed premise.
- Exercise pure mathematical functions under quantifiers on collection predicates and tagged sums. Keep purity and termination obligations explicit for Odin callbacks.
- An `@(opaque)` definition is opened together with the ones around it. A recursive pred can't be about a package variable, it needs a parameter for that.

## Proof coverage

Use [test/STATUS.md](test/STATUS.md) as a dated baseline. Reproduce each failure with the current binary before changing the proof.

- A false lemma can cost the proofs below it. If a theorem is proved with the help of a lemma that fails, it is tried again without it. If it is *not* proved, it isn't tried again, and it should be.
- What a procedure shows at a `return` isn't known for its next clauses. In the rotations of the [red-black tree](test/language/heap_nodes/red_black_colors/red_black_colors.odin) it took 9 to 20 s with the general clause last, and 4 s with it first.
- Stabilize `best_seating`, both heap versions of `extract_min` (and `heap_sort` with them), `cross_out` and `euler_sieve`, `sqrt` in `sf`, `of_two` in `list_removal`, `algo3`, `compile`, `initnext`, `transitive_closure` and `sort` in `verifythis_fm2012_LRS`. Use `-repeat` with fixed budgets and compare the same worker counts.
- Make [edit distance](test/toccata/edit_distance/FRICTIONS.md) insensitive to variable renaming. Check `distance` before and after the rename.
- Establish the missing rounding facts for [Dekker](test/boldo/dekker/dekker.odin) and [Malcolm](test/boldo/malcolm/malcolm.odin). For [the sieve](test/toccata/sieve/sieve.odin), prove the factor bound for composite integers.
- Run `-audit:mutations` over the Toccata examples. Separate equivalent edits from changed behaviour that the contracts miss. Add small original programs with independent native controls and extend coverage of Odin's `core:` packages.

## Engine and performance

- `Everything` with a split by order and without the search for instances is faster for the collections, but it loses `has_value`. Maybe both, one after the other.
- Move the remaining record, enum and unknown-type solver handles out of shared declarations. Measure setup time and retained memory before adding more arenas. Exercise cancellation and retry with one worker.
- Exclude handwritten invariants from training candidates when measuring discovery of missing invariants. Compare the learned schedule with the timing table alone.
- Track one second per 1,000 lines and a 20% reduction in source size against a named baseline. Retire duplicated rules and keep proof outcomes, conditions and diagnostics intact. Use the [measurement procedure](ARCHITECTURE.md#how-to-measure-progress).
