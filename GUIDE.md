# 1prover for somebody who is new here

Every source file begins with a comment about its idea. So this only says in which order to read them, what they can't tell you, and what has already gone wrong. Why it is built like this is in
[ARCHITECTURE.md](ARCHITECTURE.md), what comes next in [TASKS.md](TASKS.md), and what was tried before in [HISTORY](HISTORY/README.md).

## What counts, in this order

1. **Nothing false is ever proved.** One wrong fact proves everything, so this comes before all of the rest.
2. **Few clauses.** Best is none besides `requires` and `ensures`. Whoever has to write an invariant has found a friction.
3. **Speed.** The goal is one second for 1000 lines of Odin. The first proof of `test/` takes more than ten times as long today.
4. **Messages that are true.** `WRONG` is only said with an input that broke a run of the real code. Everything else is `NOT PROVED`.
5. **Little code.** No special cases: a rule that only helps one example isn't wanted, the general one behind it is.

1prover is written in Odin and only knows Odin. Examples from C, Java or WhyML are translated, never supported.

## The way of one run

| Step | Files | What happens |
| --- | --- | --- |
| Read | `main` `flags` `packages` `source_files` `proof_files` `clause_parser` `syntax_tree` | Odin's own parser reads the code, `clause_parser` the clauses |
| Collect | `collect` `names` | Each procedure and lemma with clauses becomes a `Theorem`. Names get their package in front of them |
| Execute | `theorems` `statements` `expressions` `calls` `loops` `endings` `ghosts` `places` `modifies` `defined` `goals` | The body runs once on unknown values. What has to be true becomes a `Check`: `path ==> condition` |
| Meaning | `clauses` `definitions` `counting_preds` `generics` `formulas` `induction` `procedures_in_clauses` `schemas` | What a clause and a pred say, as a formula for Z3 |
| Values | `types` `values` `numbers` `bits` `reals` `ieee` `finite` `matrices` `bytes_of_values` `strings` `unions` `maps` `lists` `subslices` `slices_in_structs` `heap` `package_variables` `procedure_values` | What an Odin value is for Z3 |
| Ask | `jobs` `proofs` `queue` `attempts` `choices` `solver` `processes_unix` `processes_windows` | One process for each theorem, one for each attempt. All attempts are in one queue, there are no stages |
| Make it easier | `products` `quantifiers` `instances` `witnesses` `frames` `bounds` `word_order` `known_calls` `built_in_facts` | A question is changed into one that Z3 is better at |
| Find what is missing | `guesses` `guesses_from_clauses` `equations` `ideas` `unsaid` `automatic_lemmas` `discovery` `rewriting` | Invariants and lemmas that nobody has written. A proof decides if they are used |
| Say why not | `runs` `samples` `code_of_clauses` `libraries` `running/support` `small_world` `counterexamples` `explain` `compiler` | The code is compiled with its clauses and runs with thousands of inputs |
| Tell | `messages` `log` `tree_printer` `results` `report` `events` `tools` | A goal and a message are records. The text and the JSON are both written from them |
| Keep | `cache` `memory` `questions` `knowledge` | What has worked, for the next time |

New to the clauses? [clauses.odin](test/language/clauses/clauses.odin) has all of them in one file that is proved.

A good order for reading: `theorems`, `statements`, `clauses`, `definitions`, `loops`, `queue`, `solver`, and then what you need.

To see one theorem from the outside: `-show:checks` lists what had to be proved, `-trace:search` what was tried, `-trace:ast` how a clause was read, and
`-trace:smt` everything that Z3 was asked. `-save-trace:file` writes a line of JSON for every step, with its time.

## What a proof is here

A check is proved if Z3 can't satisfy `path && !condition`. So **whatever gets into the path has to be true for every value**, also for the ones that
no program has. These have been real bugs, each of them made something false provable:

- `len(a[i:]) >= 0` as a fact. It isn't one for `i > len(a)`, and a clause can say `a[i:]` for any `i`.
- A fact of one branch that was also there in the other one, because its condition got lost when the formula was simplified.
- A `Zahl` is exact and an `int` wraps. A lemma about all `Zahl` says nothing about an `int` that has overflowed, and the other way round.
- `a[k:k][0]` read as `a[k]`: an index outside of a slice has to stay unknown, and has to be the same unknown thing everywhere.
- A `forall` in the body of a recursive function for Z3 5.1.
- A guess that was used although the run that should have thrown it out hadn't come to an end.
- `forall x: int :: x == 0` after `x := 0`, because the name inside was taken for the one outside.
- A loop that writes through a pointer from `new`, which wasn't in the list of what the loop changes.

So for each new fact there are two questions: for which values is it wrong, and what could be proved then? The answer to the second one belongs into
`test/wrong` as a lemma whose name ends with `_wrong`. What isn't supported has to end in `unsupported()` or `clause_error()`, never in a formula that
is only nearly right.

## How to check a change

| | |
| --- | --- |
| `odin check .` | does it compile? |
| `make release` | builds `./1prover` with `-o:speed`, and signs it. `make` alone builds faster, and what comes out is slower |
| `make units` | the unit tests, some seconds |
| `make checks` | [The checks](checks/run.py) compare 1prover with native Odin on [small programs](checks/programs.txt). They also cover false claims, floats, the heap, flags, the cache, collection contracts and 1prover's own source. Use `make checks CHECKS="floats heap"` to select suites. |
| `make wrong` | every claim in `test/wrong` in three modes. It prints nothing if all is well |
| `make verdicts` | everything in `test/`, about seven minutes on 8 cores. It fails if a proof was lost that isn't under "Still open" in the `FRICTIONS.md` of its folder, and otherwise writes [test/STATUS.md](test/STATUS.md) |

For one folder: `python3 test/verdicts.py --only test/toccata/ropes`. What isn't proved any more and shall stay like that is written into the notes with `--accept`.

- Z3 is chaotic. Another name for a variable can make a proof ten times slower, so a single theorem says nothing about a change. Compare all of `test/`, a difference below 5 % is noise.
  `--dump FILE` keeps the results, and `--baseline FILE` compares with them.
- Times only mean something if nothing else is running.
- `-cache:refresh` for every comparison. For a really fresh start give it another home: `HOME=$(mktemp -d) ./1prover ...`.

## With a debugger

```sh
odin build . -debug -extra-linker-flags:"-lc++" -out:/tmp/1prover-debug && codesign -s - -f /tmp/1prover-debug
```

- A breakpoint on a line: `br s -f jobs.odin -l 78`. On a procedure: `br s -r '^main::write_report'`. Without `-r` the name isn't found.
- Where is it now? `lldb -p PID --batch -o "thread backtrace" -o "detach"`. One run is a tree of processes: one for each theorem, and one for each attempt. Most of them wait in `wait_for` for
  their children, in `take_token` for their turn, or in `begin_to_pause` because their time is over for now. The one that calculates is nearly always inside of Z3.
- `ps` shows the average of the processor over the whole life of a process, so look at its state and not at its `%CPU`.
- `-budget` adds up how long the attempts for one theorem run, and `-timeout` is about the whole run. Both go by the clock, so a busy computer can lose a proof.

## Traps

- `-only:NAME` takes the lemmas above for granted, also the wrong ones. Something that is only proved with `-only` isn't proved.
- All `.odin` files of a folder are one package. Each experiment needs a folder of its own, outside of the root: there it breaks the build. `playground/` is meant for that, and git ignores what is in it.
- After linking, macOS wants a signature: `codesign -s - -f NAME`. Without it the binary dies with exit code 139 and prints nothing. `make` does it.
- `learning/network.bin` and `built_in.1prover` are compiled in, so they only change something after a build.
- A new word or operator in `clause_parser.odin` also belongs in `tree-sitter/grammar.js`. `python3 tree-sitter/check.py` finds what is missing.
- What a func returns is only known if it is opened. `-> int` overflows as in Odin, `-> Zahl` and `-> Nat` are exact.
- `a + 1` in a clause is Odin's sum too. Compared with a `Zahl` it has to be shown that it doesn't overflow.
- `a[i]`, `x / y` and `m[k]` in a `requires` or an `ensures` need what makes them defined, before them and in the same clause or in an earlier one.
- `forall x in a :: p && q`: the `q` belongs to it as well.
- Lemmas that need each other are proved together, see `prove_together` in `packages`. Nobody counts before all of them are right.
- A proof that suddenly takes no time at all is more often a contradiction in the path than a success. Ask it for `ensures 1 == 2`.
- What is assumed when a procedure begins has to be in its clauses, or in the conditions of the result (`assumed` in `Progress`). Callers without clauses exist, and nobody checks them. Five false proofs about callbacks came from that.
- A run also looks at the clauses. If one of them calls a procedure that changes something then the run isn't what Odin does, see `needs_pure_ones`.
- Nothing but the report may write to stdout with `-json`. Z3 does that by itself after an error, so it has a handler in `start_z3`.
- Who has a sentinel has to say that it is there: `t.sentinel != nil`. Otherwise it could be `nil`, and nobody knows what `nil` has in its fields.
- A pred with `u - 1` or `l + 1` in it calculates with `int`. If a contract allows `l = max(int)` then that overflows, and the pred isn't what it looks like. Give every parameter both bounds, like `0 <= l && l <= len(a)`.
- `is_permutation(old(a), a)` says nothing about a part of `a`. `is_permutation(old(a[l:u]), a[l:u])` does, and so does the first one together with `modifies a[l:u]`.
- `ensures result == f(x)` on `f` itself only says that it returns what it returns. There is a note about it.
- A pointer parameter that the code compares with `nil`, or gives on to somebody who does, can be `nil`. For all others the callers have to show that they aren't, like an unwritten `requires p != nil`.
- `forall m: ^Node :: m.key == 0` also speaks about `nil`, and nobody knows a field of that. Write `m != nil ==> ...`. `m.key == old(m.key)` is fine as it is.
- What a recursive pred says about its first node is guessed for all nodes that it visits, if a proof about the heap fails. That only happens if no lemma has `visits` of this pred in it, so write all that is needed or nothing.
- A recursive procedure that changes nodes has to say which ones stay as they were, with `visits(p(x), m)`. Otherwise its callers know nothing about the rest of the heap.
- Before a proof with many steps: does the claim hold at this line? A tree in the middle of a repair isn't a tree, and 1prover only says that it finds no proof.
- A false lemma is also tried by the proofs below it, and can take their time. Repair the first message first.
- `decreases x.key - min(int)` overflows, and isn't proved. `Zahl(x.key) - min(int)` doesn't.
- Z3 can give up although there is a proof, and with other random numbers it finds it. 1prover asks again at the end. Something that is only proved then is fragile, and `-repeat:5` shows that.
- Whoever saves a struct to put it back later needs `own_storage` from `arena`: a copied struct in Odin shares its arrays and maps.

## Clauses that are worth something

`ensures result >= 0` is proved for a procedure that always returns 0. Say what the code calculates, with a pred that a reader would believe at once,
and then let 1prover tell you if that is enough:

```sh
./1prover FILE -audit:mutations
```

It makes small mistakes in the code and lists the ones that nobody would notice. When a proof fails:

- `-test` runs the code and shows an input that breaks a clause. Always begin with this one, most of the time the clause is wrong.
- `-show:invariants` prints the invariants that were found, so you see which one is missing.
- `-ask:"12: x > 0"` tells if something is always true at a line.
- `-audit:hints` lists what isn't needed anymore. Then take it out.

Clauses in a `.1prover` file belong to a contract. It names the loop by its number or its label, and a statement by its code:

```
@(verify = "solutions.odin")
waypoint_distance :: contract {
	ensures result >= 0
	loop 1 { invariant 0 <= position && position < 6 }
	before "return total" { assert total >= 0 }
}
```

## Style

Short sentences in simple words, in comments and in messages. A comment says why, the code says what. Names are whole words. Something that is needed
twice becomes a procedure, something that is needed once stays where it is. Tabs, and lines of up to 150 characters. Look at a neighbour of the code
that you change and write it like that.

## If several people or agents work here at the same time

- Look at `git status` first. Changes that aren't committed belong to somebody, so no `git checkout`, `restore`, `stash`, `reset` or `clean`.
- `./1prover` is for everybody. Build your own with `-out:` somewhere else, and give it to the scripts as their argument.
- A task is in [TASKS.md](TASKS.md) with a name next to it while somebody works on it.
- A message is deleted when it was answered. What is worth keeping goes into [HISTORY](HISTORY/README.md), into the code, or into a test.
