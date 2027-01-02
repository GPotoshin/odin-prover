# 1prover about itself

Contracts for the source of 1prover. Each `.1prover` file here belongs to procedures in the root of the project, and the code there has no clause in it.

```sh
sh 1prover_formalisation/check.sh ./1prover
python3 1prover_formalisation/coverage.py --list
```

The first one proves every file alone and then all together, without the cache. It now runs every
check even after one has failed, and ends with `N of 16 checks failed`, so one broken contract no
longer hides the state of the rest.

**77 contracts: 75 proved, 2 trusted.** Two of the proved ones (`time_of`, `is_provable`) hold only
if no float is NaN or infinite, and `index_byte` and `last_index_byte` stay trusted because their
bodies are SIMD.
Coverage counts 62 of the 2,106 procedures in the source.

| File | What it's about |
|---|---|
| `core`, `intervals` | what an interval of numbers contains after `+`, `-`, `*` and a union |
| `more`, `names` | how names, files and numbers are read |
| `witnesses` | `gcd`, and products that are packed into a word |
| `predicates`, `views`, `limits` | questions about types, theorems and values |
| `answers`, `functions`, `report`, `samples` | what Z3 answers, exact functions, the slowest check, and examples |
| `checks/goals` | what a check is about, and that being the same check is an equivalence |
| `checks/messages` | which kinds of message count as a failure, and that their names say so |

## What it has found

- **Mistakes in the code**: an interval that was too narrow at its ends, `line_in_file` and `is_list` without a check for `nil`, two names that were declared twice in the library for the runs, and an allocator that was
  taken for a length.
- **Contracts that were wrong.** `minus(max, max)` is `min`, and `is_promise` got a new kind of goal. The example came at once both times.
- **Something slow**: which procedure reaches which took the cube of all procedures.
- **A message table that could drift from its range.** `is_failure` is a range of the enum and
  `KIND_NAMES` is an array of its names, so the two could say different things. `checks/messages`
  now proves that every kind in the range has one of the failure names, which is what would have
  caught a new kind inserted in the wrong place.

`min(i128)` and `max(i128)` are the ends of an interval that has none, and ordinary numbers too. So `minus` needs five clauses. Everybody who uses it is fine with a wider interval, so nothing false follows from it.

- **A lemma after a contract was dropped without a word.** Now every lemma counts, wherever it stands.
- **A name that was forgotten.** `is_built_in_call` got `byte_swap`, and its contract here said at once that it is a new one.

## What is in the way

What isn't any more: `limits_of` reads the package variable `verifier`, and `lookup_position` searches in
a slice of records with pointers in them. Both are proved about the real source since 1 January 2027.

Nearly every other procedure has a `^Type`, a `^State` or a `^Theorem`. They can be read, as long as only fields with simple types are used, and not changed.

| Procedure | What 1prover says |
|---|---|
| `is_polymorphic` | `a loop over this isn't supported`: a field of `Type_Name` is a slice of the same type |
| `line_of`, `quick_job` | `Theorem` has an owner, and that has an arena |
| `answers_of` | a loop over `LIMITS`, an array of the package |
| `same_or_not` | the type `tokenizer.Token_Kind` |
| `without_dollars` | `strings.replace_all` has no contract |
| all of `formulas` | `^z3.Ast` is nothing that it knows |

Two more that cost time and are worth knowing before writing the next contract:

- **A contract cannot mention itself.** `ensures result == is_same_clause(b, a)` inside the contract
  of `is_same_clause` is refused with *"in its own clauses 'is_same_clause' can only be used with its
  parameters, as what it returns"*. Symmetry and transitivity therefore have to be lemmas, which is
  why `checks/goals.1prover` has five of them and only three contracts.
- **`use` takes an axiom or a lemma, not a contract.** *"only an axiom, or a lemma from above, can be
  used here"* — a contract of a procedure is applied by itself, so writing `use` for one is an error
  and not a hint.

And one about the files themselves: everything in this directory is **one package**, so a new
`.1prover` file changes the theorem list of runs that have nothing to do with it. Adding a contract
on `goals.odin` made the unrelated `more` check report `is_invariant`, a nested procedure of
`is_same_clause`. The two new files therefore live in `checks/`, and their paths say
`../../goals.odin`.

A name that starts with `FF_` in a package that is verified can be the same as one in `running/support.odin`, which becomes a part of it.

## The rest of the friction in this tree

The language-level gaps that the tour of Odin runs into — declarations that are never elaborated,
build tags that are ignored, `#unroll`, pointers, `cap`, `defer`, `bit_set` backings, and three
crashes (`for b in 0..<3 { break }` with a clause, `[?]int{…}`, and a `proc()` compared with `nil`) —
were written down from the 275 examples of [Odin's overview](https://odin-lang.org/docs/overview/)
in a report that lived in `playground/`, which is now ignored by git and gone. Their headline is in
[HISTORY/FRICTIONS_AND_FIXES.md](../HISTORY/FRICTIONS_AND_FIXES.md), and what is still open is in
[TASKS.md](../TASKS.md). The ones above are the ones that stop this directory.
