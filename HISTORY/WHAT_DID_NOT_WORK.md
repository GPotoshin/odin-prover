# What didn't work

Some of it was only slow, some of it proved things that are false. The mistake behind most of them: something that was right in one place was used everywhere.

## False proofs, and what was behind them

- **Two inductions in one proof.** "True for a smaller `i` and any `j`" and "true for a smaller `j` and any `i`" proved each other in a circle. A lemma has one induction for all of its checks.
- **Quantifiers in recursive functions of Z3 5.1**: one call was proved to be 1 and 2. They are functions of their own now.
- **A lemma for the wrong numbers.** `x + x > x` is true for `Zahl` and false for an `int` that wraps. `x == x` is right for every number and wrong for a NaN, and with the bits it was a fact about one. `x*x != 2` is
  right for every `f64` and wrong for a real number. A fact belongs to the model in which it was proved.
- **Intervals that are too narrow** are as bad as a false axiom, because "this can't overflow" follows from them. And a typed constant that loses its type: with `X: u8 : 200`, `x += 100` gives 44.
- **Names replaced by their spelling.** The value of a local variable was put wherever its name stood, also behind a `forall` with the same name. So `forall x: int :: x == 0` was proved after `x := 0`.
- **A search with a limit where the answer has to be complete.** "Does this procedure change its parameter?" looked five calls deep and then said no. The next version said yes at the limit, every recursion
  seemed to change everything, and 196 proofs were gone. Such a question needs a set of what was already seen.
- **A pred and a procedure with one name.** The clause meant one of them and the reader the other. That is refused now.
- **Checks that believe that two parts agree.** `result == a + b` was exact in one place and wrapped in another, depending on which side was read first. Now it is one more small goal that both are the same.
- **A proof that was remembered without what it relies on.** After an axiom was changed, the cache still said "proved" for what had used the old one. What a proof rests on belongs into its key, and the same for a remembered failure.
- **"Nobody else has it."** After `t := s` both have the same map, and a returned slice can be a part of a parameter. Whoever writes to one of them changes the other. Now a value with a map has one owner, and a copy is refused
  if one of the two can still be changed.

- **`nil` for what isn't a pointer.** The state of a variable said if it is `nil`, and for a union or a map it said nothing. That was read as "it isn't". So after `shape = nil` the branch `if shape == nil` was never
  taken, and `ensures result == 2` was proved for a procedure that returns 1. Now "nobody knows" and "never" are two different answers.
- **A given procedure with another type than its numbers.** `f: proc(n: Zahl) -> Zahl` was cut to an `int` before and after each call, so for a large `n` two different numbers were the same one. `1 == 2` followed from that.
- **A parameter that nobody compares with `nil`.** `if n == nil {return 1}; n^ = 2; return 2` was proved to return 2, because pointers were never `nil`. Now they can be, if the code asks.

## Proofs

- **The counting sort as one proof.** The recursive count, both loops and the permutation together took 91 to 120 seconds and always missed one equality. More `use`, explicit premises and a limit `k <= 4` didn't
  help. Smaller procedures did.
- **Clauses that say the same aren't equally good.** `0..<v`, `v` and `v+1..<k` as three clauses weren't kept by the loop, one clause over `0..<k` with an `if` was.
- **Taking out everything that a hint calls unnecessary.** Without the invariant of `count_into` it was still proved, and took 223 ms instead of 31.
- **A proof without `-disable:lemmas` isn't worse.** That mode is there to find false lemmas in `test/wrong`. True theorems may need the others.
- **A concrete trace instead of a theorem.** `[0, 1, 0]` was sorted and proved in 42 ms, and that says something about `[0, 1, 0]`.
- **More time.** It makes "not proved" out of "not proved", later. LeetCode 26 once used 198 seconds without an answer, so there has to be a limit for the work.

- **Opening a recursive pred for every node that a clause speaks about.** Each one makes its children, and those make theirs. Now it is only opened for the nodes of the code, and only at the parameters that change on the way.
- **Looking at everything in a fixed order.** Z3 can split by the order of the cases instead of by what was useful. For lemmas about nodes that is the difference between 40 s and 2 s. For everything else it lost
  `registers`, `symbolic` and `string_search`. So only questions about nodes and second attempts do that.
- **`n + 1` for every `n` that is there.** A pred like `above(x, n + 1)` needs it, but then `n + 2` is there too, and so on. Now only what a recursive call looks at gives a new one.
- **Joining all ways through a procedure.** A record that is written out and the variable that it came from were joined field by field, and then `buffer_write` was never proved. Ways that come from different loops
  made `get_token` worse too. Only ways that know the same about the same variables are joined.
- **Proving only one of several equal checks first, and letting the others wait.** 147 of 167 theorems instead of 153, because the one that waited was often the easy one.

## Code

- **Stopping somebody that others wait for.** One process compiles the code for all theorems of a file. It was stopped when its own theorem was proved, and the others waited 20 s for a library that never came. One run in
  14 did that. So it was allowed to finish, and then 14 of 243 folders took 25 s longer: 1prover was done, but one of its processes still waited for a library that was deleted by then, and kept the output open, so `1prover … | less`
  didn't end. 30 repetitions into a file didn't show that. Now it finishes, holds no pipe and no output that isn't its own, and ends if nobody is there any more. `test/verdicts.py` complains if a run takes longer than it says.
- **Setting the same thing at every place by hand.** Each new process had to say who its parent is, and two forgot it. `start_process` does it now.
- **Copies of maps and arrays.** `b := a` copies the head of a map and shares its slots, and when one of them grows, the other reads what was freed. That was the panic in `dynamic_map_internal.odin` which had looked
  like a race for weeks, and later the reason why `try_ideas` lost facts. Whoever puts a struct back uses `own_storage`.
- **A rewriting for every construct.** `for &x in a`, `p := &a[i]` and `s := a[1:]` each replaced a name by the text that it stood for. Each was right for the cases it was written for, and crashed for the next one. One
  idea, a place that has several names, replaced them.
- **A copy of the source text.** `words_of_node` finds the words of a node by their address. In a copy it finds nothing, and a unit without any float went from 0.4 to 14 seconds.
- **One list for two meanings.** `theorem.found` has the lemmas that 1prover chose itself. With those of a `use forall` in it, `colis` began again and again, 50 seconds instead of 23.
- **Random values for a type that isn't the user's.** An exact number with a count of 9223372036854775807 stopped the support code, and the user read `WRONG`. What stops there says nothing about the program. And in
  `running/` all built-in names need `ff_builtin.`, because a user's own `max` hides the other one.

## Speed

All of these were measured and thrown away: structs without holes, `i32` for positions, `#packed`, arrays of fields, one table instead of four maps (all 0 %), one prepared solver for all attempts (2 % less work, some
proofs later), preds with `@(opaque)` that stay closed when a proof only mentions them (0 %), one Z3 context for each attempt (three proofs lost), Z3 without strings (12 proofs of `colis` lost).

## Working together

- Logs, messages and copies next to the source. After some days nobody knew which of them still told the truth. Experiments go to `playground/`, and the conclusion into a test or in here.
- A script with `perl -i` emptied ten notes that weren't in git. Commit before changing many files, or write them with something that can fail without losing them.
- A table of what isn't proved that is kept by hand is wrong a day later. `test/verdicts.py` writes it now.
