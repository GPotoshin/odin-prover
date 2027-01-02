# 1prover architecture

[GUIDE.md](GUIDE.md) maps the files. This document records the design for explicit static types, the rules already in use and the order in which to change the engine.

The smallest useful unit of verification is a source declaration with a contract. The user needs to know which obligations passed, which assumptions the proof uses and what to inspect when it fails. A faster search is useful only if those answers remain sound.

## Decision for the static type system

**Check an expression once in its declaration and specialization. Every proof attempt and every generated example must use that decision.** Keep both parsers. Keep the symbolic evaluator and native Odin generator. Share the checked program between them. Start with clauses, where 1prover owns the language. For executable Odin, keep `odin check` authoritative and resolve only the subset the verifier models.

### Why the boundary belongs before proof search

Consider this invalid input from the [type checks](checks/guards/static_types/types.1prover).

```odin
same :: pred(a: i8, b: u8) { a == b }
call_literals :: lemma() { ensures same(1, 1) }
```

The literals fit the two parameters. Inside `same`, the comparison still needs an explicit conversion. Previously the hidden predicate check failed on symbolic parameters, the evaluator tried again with two numerals, and the same run printed an error and returned `proved` with exit code 0. A numeral in Z3 can also come from a cast, a constant function or simplification. Its shape cannot tell us whether the author wrote an untyped literal.

The current fix preserves typed operands through conversions and propagates a failed predicate check. Callback matching also checks parameter types, arity and result, including a type variable bound only by the callback. These are local fixes. The following table shows where the remaining decisions move.

| Question | Current source | Owner after migration |
|---|---|---|
| What did the user write? | `clause_parser.odin`, Odin syntax, `proof_files.odin` | Parsers retain spans, explicit signatures, local names and attachment sites. |
| Which definition is called? | `narrow_meanings`, `meaning_for`, `match_types`, `evaluate_pred` | The checker resolves each call in its lexical scope and records the selected specialization. |
| What is the type of this expression? | `Value` during evaluation, separate guesses such as `type_in_clause` and `is_real_node` in `code_of_clauses.odin` | A checked expression records its type, operation and conversions. Both consumers read it. |
| Is an unused definition valid? | `unused_definitions` and `execute_definitions` create proof work with fresh values. | The checker visits all concrete bodies. Generic declarations get signature and scope checks immediately, then body checks for each required instance. |
| Can this call change storage? | Place, heap, slice and package variable analyses | A shared call summary names possible writes. Each storage model implements the update. |
| Which solver objects represent this type? | `Type_Encodings` owns the sort, range function and stored slice tuple for each type. Record, enumeration and unknown type declarations still hold some handles. | The current solver context owns all mappings from semantic types to sorts and terms. |

### Target order of work

1. **Load and bind.** Attach sidecars, resolve imports and select file-local `when` branches in the target environment. Keep the current isolated selection context until all supported compile-time expressions have a constant evaluator. Register declarations and signatures before checking bodies so mutual references work. A declaration has a package, source location and identity even if another file uses the same spelling.
2. **Check and specialize.** Check explicit parameters and results, binders, field selection, operator domains and both arms of run-time conditionals. Infer local `:=` bindings and contextual literals. For a group, filter by arity, unify the full signature, check `where` constraints and require a unique best candidate. Record the candidates in ambiguity diagnostics. Never select by declaration order.
3. **Close over calls.** Register a specialization before visiting its body so recursive calls return to the same entry. Key it by declaration, type arguments, exact constant arguments and any callback identity used for specialization. Keep the signature of a procedure value separate from its possible targets. Compute effects over recursive call groups until no new writes appear. Refuse an expanding specialization chain with a diagnostic.
4. **Freeze the checked package.** Finish all required checks before accepting proof certificates or dispatching workers. An invalid definition has one primary diagnostic at the offending expression. Report affected callers with their call sites. Valid Odin outside the supported model gets a specific unsupported reason. Independent declarations can still run. Require the compiler result before publishing success.
5. **Generate and discharge goals.** Use the checked operations to construct path-sensitive obligations. Search can vary the strategy and representation. Replay examples using the same operations. Keep proof conditions, dependencies, termination and the result of replay attached to the original declaration through finalization.

### What to store

Keep `Ast_Node.type` as the syntax kind. A node may be used for both `T = int` and `T = f64`. Give each checked body a table indexed by expression occurrence, with separate entries for inserted conversions. Store only what a consumer needs.

| Data | Meaning |
|---|---|
| Origin and binding | Source span, binder, field or resolved callee. An inserted conversion points back to the operand that required it. |
| Operand | Value, assignable place, type or compile-time constant. Keep the exact constant until context determines its type. Store a numeric generic argument as a number, separately from a type argument. |
| Semantic type | Interned source type, including signedness, width, distinct identity, element, length or procedure signature as applicable. Preserve source distinctions even when representations coincide. |
| Operation and children | Selected operation, converted operands, result type, evaluation order and the rule for definedness. Keep large payloads such as argument lists in body-owned arrays. |
| Storage and calls | A path rooted at a binding, or a call with a checked signature and effect summary. The path names the storage. The execution environment supplies its current contents. |

This follows the separation of operand mode, type, exact value and source expression in Odin's `src/checker.hpp`. Reuse 1prover's interned `^Type` where it preserves identity. Move solver caches out before sharing these objects between attempts. Keep `Value` for execution state such as a term, slice length or storage identity. Synthetic columns and lengths for a predicate belong to its encoding and must never change its source arity.

### Rules that both consumers must follow

- **Numbers.** With `x: u8`, `Zahl(x + 1)` checks the machine addition before lifting the result. `Zahl(x) + 1` adds in the integers. Preserve the existing agreement obligation where a clause permits two readings. Check literal representability before conversion. An explicit `int(1)` has type `int` even after folding. Keep `Zahl`, `Nat`, `Real` and `#Real` explicit in the checked operations. Trying bit vectors or IEEE arithmetic cannot change overload selection.
- **Definedness.** Type-check all subexpressions. Emit bounds, divisor, overflow and precondition goals only where evaluation reaches the operation. For `i < len(a) && a[i] > 0`, the second operand still needs the lower bound. Record whether indexing uses executable bounds or the total logical array rules described below. A missing native implementation of a guard must disable that replay. In particular, replacing `is_disjoint` with true cannot justify a counterexample.
- **Effects.** A procedure type says how to call a value. Non-nilness, purity and the permitted writes need separate evidence. Copying a callback preserves possible nil and target values. For an unknown effect, conservatively forget all possibly changed cells or refuse the call when the frame cannot be checked. Never equate repeated results solely from matching argument types. Exercise the [callback witnesses](playground/break_features/assumptions/main.odin).
- **Storage.** Evaluate actual arguments and entry regions once. Apply a callee's effects through the caller's places, including package state. Preserve the distinction between copying a slice header, writing a backing cell and changing a heap field. Share the type-directed walk through aggregate fields for snapshots, updates and replay. Keep address identity, storage equality and language equality separate.

### Allocation and trust

| Lifetime | Owns | Release rule |
|---|---|---|
| Run | Flags, worker accounting, copied messages, results and certificate data | Results own every string and witness needed after package cleanup. |
| Package | Source bytes, syntax, declarations, specialized bodies and effect summaries | Freeze before worker dispatch. Release after the last reader. A longer-lived type interner must own or drop all references into this storage. |
| Attempt | Mutable environments, goals, solver context, cached sorts and terms | Drop together on retry or cancellation. Keep `own_storage` for speculative copies with mutable maps and arrays. |
| Scratch | Temporary candidate lists, traversal stacks and formatting buffers | Restore a scoped mark. Nested work must avoid a scratch arena that holds live input, as in RAD Debugger's `base_thread_context.h`. |

Use the existing arenas and process boundaries first. Measure allocation and retained bytes before adding pools. A worker that exits already releases its private storage. A long-lived parent must copy results out. In particular, no solver handle or pointer into scratch belongs in a checked body or certificate.

Cache a checked instance only with its selected declarations, imported dependencies, target, compile-time choices, semantic options and rule version. Use stable fingerprints across runs. Keep worker counts, budgets and search hints out of type identity. Invalidate older certificates when a semantic rule changes. A cached result still goes through dependency and assumption checks.

The [rectangle example](playground/rectangles/model_gap.py) illustrates a separate limit. A correctly typed identity over four arbitrary edge values can be a valid proof and still say nothing about the integral of a given function. Expose which definitions, hypotheses and trusted steps connect a model to the claim. Small independently checked proof steps can reduce trust in search. They cannot supply a missing hypothesis.

### A self-verification test for the design

The [contract for `limits_of`](1prover_formalisation/intervals.1prover) currently produces a finite-float condition even though [the calculation](numbers.odin) reads integer bounds, the type description and `verifier.is_small`. The self-verification suite requires an unconditional proof. Use this example to test field-sensitive read summaries. Track the fields actually read through parameters and globals, including reads by callees and whole-value operations such as equality. If a call can inspect the whole object, retain that dependency. Only discharge a condition when the proof is independent of it. Keep a negative control that actually reads a float and can see NaN.

## Rules already in use

### One verdict per declaration

Keep the source file, line and declared name together. Different packages can declare `max`. The suite previously lost results by indexing them only by name. A call into a procedure without a contract can fail inside that procedure. The diagnostic belongs to the calling theorem and must still identify the callee.

`results.odin` collects the proof dependencies before exposing a verdict. What is said about a result is a `Message` (`messages.odin`): a kind, a place, the theorem, the clause, and the evidence with the values, the round of the loop and what the code returned. The terminal text (`log.odin`) and the JSON (`report.odin`) are both written from these records, and nothing parses text any more.

`exit_status` decides the exit code for both views. The proof flag stays false on input errors, interrupted runs, example-only runs, trusted-only runs and unproved termination. Proof conditions remain attached to individual rows. An accepted assumption does not certify its implementation.

### One record for what has to be shown

A `Goal` (`goals.odin`) says of which kind an obligation is, which clause it is about and who asks for it. The search, the messages, the runs and the memory of old proofs all read the kind, so a new sort of obligation is one more kind and one more line in `failure_of`. Before that each of them compared pieces of text.

### An operation has to have a value

`defined.odin`. For Z3 `a[i]` is something for every `i`, and so is `x / 0`. A clause that says something about it would be proved for the wrong reason. So a `requires`, an `ensures` and an `assert` have to show that each operation in them is defined where it is used, and `&&`, `||`, `==>` and `if` count from left to right. A `func` can have its own `requires`, and that has to hold wherever it is used. An `invariant` is only a guess until it is proved, so it doesn't need that.

Inside of a pred, a lemma and an axiom, an array has no end. Otherwise each of them would need its bounds in the statement, and the induction would have to carry them along.

### What a clause calculates with

`a + 1` for an `int` is the sum of Odin, also in a clause. Where it meets a `Zahl`, both readings are possible, so it has to be shown that they are equal. If they aren't, the clause is refused and the message has both spellings. A silent choice would be a wrong proof for one of the two readers.

### `modifies` is a set of places, evaluated once

`modifies.odin`. A `Region` is a parameter and the way into it, with the values at the beginning. `change_place` is the only procedure that writes, so that is where a write is compared with the regions. What a callee writes is compared as a whole region. A call and a loop get the opposite for free: outside of the regions everything is as before (`outside_of_regions`). A write that puts back the old value is a write too, because somebody could look in between.

### What a pred says about a heap that has changed

`frames.odin` and `instances.odin`. A recursive pred over nodes is a function of its arguments and of the field maps it reads. After a write it is another question, and three things connect the two:

- **The frame.** If the pred looked at no node that was written to, both answers are the same. `visits` is that set of nodes. With an `exists` in the pred only one direction is known: what was true is still true.
- **The same question in the other heap.** What is asked in one heap is asked in those before it, for at most 4 heaps in a question (`MOST_HEAPS`).
- **The next step.** Where a pred hands on `n + 1`, its recursive calls give the new number. A rule for every `n` would never end.

### A clause that nobody wrote

`unsaid.odin`. A procedure that calls itself knows only its own clauses about those calls. If the proof fails, one more clause is tried: that the rest of a slice stays (`modifies`), or that a part is only rearranged (`is_permutation`). It has to be proved like the others, the log names it with `FOUND`, and callers don't know it.

`counting_preds.odin` changes no meaning either: a pred that only goes through a range gets its `forall` only if the recursion fits exactly, and otherwise it stays recursive.

### Who may end a process

`start_process` is the only way to get a process, and it notes who started it (`started_by`). Whoever waits for something asks `is_orphan()`. The process that compiles a library works for all theorems of a file, so the end of one theorem doesn't stop it.

### A witness is chosen by the caller, for all of them

A `witness` is a value that the proof of a procedure takes as given. The caller shows that one exists with the `requires`. Then the `ensures` hold for every one that fits, and not only for the one that was found, because the procedure was proved for all of them. That is why a witness can't be assigned.

### Contracts find their code by what it says

`proof_files.odin`. A contract names a procedure, `loop 2` or `loop name`, and `before "code"`. There is no position and no hash in it, except for `trusted`, where the hash says which body somebody has looked at. If something isn't found, or found twice, it is an error in the input. A clause that nobody looks at any more would be the worst kind of failure, because everything stays green.

### Flags are a table

`flags.odin`. The name, the kind, the place, the text of the help and the older spellings are in one row, so a flag that isn't in the help can't exist. What the memory is used for is one value with five names (`-cache:`) instead of flags that contradict each other.

### Mutable recursive records

A field tagged `verif:"heap"` selects address identity for the enclosing record. The ordinary structural encoding is still useful for immutable inductive lists and trees. It cannot represent a back edge. For a tagged record, a pointer is nil or an address. Each field is a map keyed by that address. A write through a local or parameter updates the same map. Different pointers can have identical payloads. The verifier checks nil access in executable code.

[heap.odin](heap.odin) uses the existing environment, ghost variables and map stores. The entry and label environments capture the field maps for `old` and `at`. For example, `old(a.next).mark` reads the current mark at the original successor, while `old(a.next.mark)` reads its original mark. Inlined helpers return the changed maps. A contracted call or loop replaces every potentially modified map with a fresh one, so surviving facts need a frame condition or invariant. The effect calculation follows direct calls to a fixed point and rejects untracked indirect writes.

A child slice has an immutable base and length for each owner. All child slices of one node type share a cell map indexed by base plus index. Unequal owners do not imply disjoint slices. An executable index must be within its own header's length. Detached views, resizing and potentially overlapping standalone slice arguments with writes are outside this model.

For a finite set of live nodes, `heap_false_count(p.mark)` counts the locations with a false mark. The selector identifies the node type and field, so the count is independent of the current value of `p`. A store updates the count by the old Boolean indicator minus the new one. Writing true twice through aliases decreases it at most once. The starting count is an unknown natural and the resulting count is nonnegative because only live locations can be written. A recursive push decreases this rank even on a cyclic graph. A pop or swing needs a separate measure of the pending work.

The model assumes live, typed nodes and ordinary slice backing storage separate from the node records. `new` and `new_clone` of a node take the next address: a counter for each node type only grows, so a new node differs from all that were there before. It excludes `free`, `new` of a node with a slice field, storage reinterpretation and concurrent mutation.

A predicate that follows the links is the least relation with its rules, over the field maps it reads. So `is_tree(x)` can only hold if there is no circle, and the measure for a loop that descends comes from there. The list and graph examples supply finite order witnesses in their preconditions instead. They prove termination, safe access and a marked root. Marking every reachable node and restoring every edge are further claims.

A procedure that cannot reach a node, by its parameters, its results, package variables or an allocation, has nothing to do with the field maps (`can_reach_nodes`). It can be used in clauses and gets native counterexamples also in a package with tagged records.

[The heap checks](checks/check_heap.py) exercise aliases, overlapping slices, snapshots, calls and loops. They also change one store in each of three temporary copies of the gallery and require the affected proof to fail.

### Separate examples from proof search

A concrete execution can refute a specification. An arbitrary solver state can be unreachable, and a search budget can expire on a true proposition. Keep all three cases distinct. Example execution checks lengths before calling Odin’s allocator so that an overflow is reported at its originating statement.

### Two models of a float, one after the other

A proof first takes a float for the number that it stands for (`reals.odin`). Index each error by both the exact and rounded results. Otherwise one exact operation can force the error of a different rounded operation to zero. What isn't proved like that, or only with the note about NaN, is tried again with the bits (`ieee.odin`). The two are never in one question to Z3.

A proof with numbers holds for a run in which every float is one. `finite.odin` asks for that after the proof, by induction over the run: what comes from outside has to be finite because of the clauses, read as Odin reads them (`!(x < 0)` is true for a NaN), and what is calculated from finite floats has to fit. The questions are only written down during the proof and built afterwards. Their terms made Z3 slower in a proof that doesn't need them.

Keep what is known in one model away from the other one:

- With numbers, `forall x: f64` is about every real number. In a clause it is therefore always decided with the bits, and a lemma that is proved with the bits isn't used for all numbers.
- With the bits, a lemma or a generic procedure that is proved with numbers, or for any type, says nothing about a NaN. It is only used for the floats that the program has, and the result keeps the note.
- If only the parameters of a procedure may be NaN then its callers don't get the note: whoever is proved without one passes numbers.

`#Real` is a flag on the nodes of a clause. The operators under it lift floats to `Real`, so nothing in there is rounded, except by `f64(...)`. The runs evaluate these clauses with exact sums of floats and a radius for the rest (`running/reals.odin`). If the radius leaves a comparison open then the run says nothing, so an inexact calculation is never shown as a counterexample.

### One place, many names

For ordinary local storage, `places.odin` tracks pointers, slice views, `using v` and the element in `for &x in a` by a `Place`. It names a root variable followed by fields and indices. A write through any name goes to the root (`change_variable`), and `tell_the_others` calculates what the other names see. Tagged recursive records use the address model above.

- A place can't be put in a struct or returned, so whoever can write to a variable is known from the code. Memory from `new` is a variable without a name (`#new`), and such a pointer can go anywhere.
- An `append` can move an array, and an assignment gives a slice another one. Then the names for places in it are `gone`, and using them is refused.
- What a loop or a call forgets is decided twice: by the names in the code (`follow_other_names`), and by the places that are known when the loop begins (`add_what_is_behind`). The first one can't see `p := new(int)`, the second one can't see what is declared in the body. `writes_through` follows calls until nothing new is reached. A limit on the depth would be a wrong proof for somebody.
- Two parameters that are changed are different places. The caller has to prove it (`must_be_apart`).
- `for &x in a` with simple names is still rewritten to `a[i]` before all of that (`name_elements`), because the guesses for invariants read the code, and `a[i] = ...` is what they know.

### A map is its keys

A map is a set of keys and an array of values, both total functions for Z3. The number of keys is a function of the set (`key_functions`), and its rules are only added to a question that has it in it: as a third field it cost `remove_duplicate` its proof, without being used.

### An idea works on storage of its own

`try_ideas` puts the verifier back if the invariants that it found don't help. In Odin a copied struct shares the slots of its maps and the elements of its arrays. What was added to a map stayed visible and wasn't counted, and an array that was cut and filled again had the new elements in the old one. So `own_storage` in `arena.odin` gives the running copy slots and elements of its own, and the one from before isn't touched at all. Whoever saves a struct to put it back later needs that.

### Which branch of a `when` counts is decided for each file

`choose_declarations` runs before the names of the packages are told apart, because what a branch declares has to get a name like everything else. At that point two files can have a `MODE` each, so every file sees its own names and what isn't private in the others. A wrong branch would be a wrong proof. It reads types and asks Z3, so a new context begins after it, and `start_z3` forgets the sorts of all types: a sort of another context is a crash.

### The compiler has the last word on what is Odin

`compiler.odin` runs `odin check` for every package that was asked for, next to the proofs. 1prover reads only what a clause needs, so it can't notice an unknown type somewhere else, and to check that itself would be a second compiler. A result is kept until a file of the package or of its imports changes.

### Inspect arithmetic without changing solver mode

The product pass looks up existing absolute-value declarations. Constructing a real function during inspection sets `has_reals` and changes which integer facts and induction strategies are available to later checks. The regression test in `numbers_test.odin` checks both an integer-only query and an explicitly registered absolute value.

Expression evaluation and bound propagation share interval operations for nonnegative division and remainder. An unbounded upper endpoint stays open after division by a constant. For a negative dividend, Z3's modulo can exceed the dividend's magnitude, so the modulus alone bounds it. Odin's signed remainder follows the sign of the dividend.

### The scheduler owns the lifetime of a job

Each top-level theorem job leads a process group on Unix. Its subprocesses inherit that group, including competing searches. When a job ends, stop any unused speculative example process. On an interrupt, let workers return results, then stop the remaining groups. A fatal worker signal must return its tokens and exit without retrying the faulting instruction.

An interrupted run finalizes its available results through the dependency checks. Pending obligations stay unproved. It must not publish incomplete certificates.

The Unix worker timers measure processor time. The aggregate `-budget` check in `queue.odin` adds elapsed time from running attempts to the time already charged by `note_work`. Parallel attempts spend the budget concurrently. Load can therefore change a verdict even with `-timeout` disabled. The separate wall deadline covers the proof phase, including waiting for a worker slot, followed by cleanup.

## Migration order

The first changes are in place. The [reporting check](checks/check_reporting.py) compares literal and symbolic calls, casts, callback signatures, diagnostics and exit status. The solver now resets `Type_Encodings` in `start_z3`. The [numeric tests](numbers_test.odin) reuse a source type across integer and bit-vector contexts. Example generation also clips copied source spans when replacing the package declaration, so errors still point into the original file when its package name is longer than the generated one.

| Next change | Code to retire once it works | Check before moving on |
|---|---|---|
| 1. Check scalar expressions and calls at collection time. Start with one concrete predicate, then groups and generic instances. Keep a single result per expression for both consumers. | Candidate scoring during evaluation, guessing from the first meaning in generated code and the artificial jobs for fully checked definitions. | Reverse group order. Try a wrong operand in an unused body, an untaken arm and a call with constants. The same source error must survive cache hits and changes of solver mode. |
| 2. Make conversion and operator rules produce both result type and required checks. Add the native and symbolic implementations together. | Duplicate type guesses in `code_of_clauses.odin` and any fallback that silently changes a failed operation. | Compare with native Odin using `checks/check_programs.py`, including narrowing, shifts, signed zero, NaN and overflow. A counterexample must satisfy the actual preconditions. |
| 3. Use resolved bindings to compute effects for direct and indirect calls. Keep the existing place and heap update functions. | Repeated name searches for callees, globals and fields where the checker already has a binding. | Exercise callback copies, Blaise package state, overlapping slices, recursive records and `old` snapshots. Mutating a helper must invalidate dependent proofs. |
| 4. Move the remaining record, enumeration and unknown type handles to the solver context. | The arena-wide reset in `start_z3` after the last stored handle moves. | Alternate contexts for the same package and run the heap, record, float and self-verification checks. Measure setup time and retained memory. |
| 5. Profile the remaining work. Give each attempt one owner for its process, cancellation and token. | Redundant retries and duplicated cleanup paths identified in the profile. | Repeat one-slot runs, interrupt and resume. Account for every token and every missing or conditional verdict. |

During migration, compare the old and new decisions in tests. A disagreement needs a minimal case and a decision about the rule. In production, a checked expression has one implementation of that decision. An error must stop that path. Falling back to an older evaluator after a type error recreates the original bug.

## How to measure progress

1. `make release`, and then `python3 test/verdicts.py --baseline OLD --dump NEW -j 2 --workers 4 -b 20000` for everything in `test/`. It compares by file and name. A lost proof, a missing declaration, a refusal without a reason or a false claim that is proved is an error.
2. `make units`, `make checks` and `make wrong`.
3. Speed only counts on a computer that does nothing else, with `-cache:refresh`, the same limits and the same flags. A smaller `-budget` that loses proofs isn't faster. The numbers of today are in [PERFORMANCE.md](HISTORY/PERFORMANCE.md).
4. Track the target of one second per 1,000 lines separately for a cold run and a warm run. Record wall time, total worker time, package checking, solver setup, search and replay. Keep the corpus, machine and worker count fixed.
5. Take the baseline for the 20% reduction from a named revision with `wc -l *.odin running/*.odin z3/*.odin`. Record test lines separately. Count reductions from retiring duplicated work. Preserve comments and readable procedures.

Keep search heuristics outside the logical rules. Invariant guesses, learned schedules, prior runs and example generators can suggest an obligation or a strategy. Only the checked proof and its validated dependencies can establish it.
