# Where the time goes

The goal is one second for 1000 lines of Odin. A first proof of everything in `test/` (without `test/wrong`) is at 13, and the next one only reads the cache.

## On 2 January 2027, in the afternoon

244 files and folders with 43,820 lines, and the rest as in the tables below:

| | How many | Median | 90 % | 99 % | Longest | Together |
|---|---:|---:|---:|---:|---:|---:|
| proved | 2,491 | 40 ms | 0.7 s | 5.7 s | 14.9 s | 818 s |
| not proved | 58 | 20.0 s | 23.4 s | 41.6 s | 41.6 s | 905 s |

All files and folders together take 549 s, which is 12.5 s for 1000 lines. The new ones are trees with colors and threads, so they are harder than the old ones. The slowest proofs are `duplets`, `shortest_way` and `initnext`.

The run before this one had 2,495. Six proofs differ between the two, because all cores are busy. Alone the heaps are always found, and `cross_out` needs 13 to 20 s: see "Stabilize" in [TASKS.md](../TASKS.md).

## On 2 January 2027, in the morning

244 files and folders with 42,600 lines, and the rest as in the tables below:

| | How many | Median | 90 % | 99 % | Longest | Together |
|---|---:|---:|---:|---:|---:|---:|
| proved | 2,412 | 39 ms | 0.6 s | 4.9 s | 16.0 s | 718 s |
| not proved | 54 | 20.0 s | 31.8 s | 54.4 s | 54.4 s | 899 s |

All files and folders together take 541 s, which is 12.7 s for 1000 lines. The day before it was 752 s, or 18, with 109 claims less. The slowest proofs are `cross_out` in `euler_sieve`, `duplets` and `transitive_closure`.

## On 1 January 2027, in the evening

243 files and folders with 41,480 lines, and the rest as in the table below:

| | How many | Median | 90 % | 99 % | Longest | Together |
|---|---:|---:|---:|---:|---:|---:|
| proved | 2,297 | 53 ms | 1.0 s | 11.3 s | 31.0 s | 1,281 s |
| not proved | 87 | 13.5 s | 25.3 s | 56.3 s | 56.3 s | 1,089 s |

All files and folders together take 752 s, which is 18 s for 1000 lines. In the morning it was 711 s, or 24. The 12,000 new lines are mostly small tests of the language, so a part of the difference is only that.

## On 1 January 2027, in the morning

242 files and folders with 29,555 lines, an Apple M1 with 8 cores, two of them at a time with four attempts each, at most 20 seconds of work for a theorem, nothing known from before:

| | How many | Median | 90 % | 99 % | Longest | Together |
|---|---:|---:|---:|---:|---:|---:|
| proved | 1,777 | 76 ms | 1.3 s | 8.2 s | 31.2 s | 986 s |
| not proved | 70 | 20.0 s | 35.0 s | 59.5 s | 59.5 s | 1,269 s |

- **What fails is more expensive than everything that works.** 70 theorems use more time than the 1,777 others, and always up to their limit. `-budget:3s` takes most of that away, and the
  proofs that need longer are one in twenty.
- Finding and reading the files doesn't count.
- The slowest proofs: `compare` in `add`, `compile_condition` in `double_wp`, `fill` in `queens`, `mul` in `kleene_algebra`, `query` in `fenwick`. In the evening they are `is_left_is_predicate`, `left_is_found`, `left_is_right` and `left_is_least` in `primitive_recursion`, and `difference` in `verifythis_2017_odd_even_sort_rearranging`.

`-show:timings` prints the same for one run, and its last line has the seconds for 1000 lines. Adding easy lines makes that number better and a hard theorem makes it worse, so look at single theorems too.

## What made it faster

- **Work that was done twice.** The paths of files were resolved thousands of times, the same formula was built for every attempt.
- **One queue for all attempts**, with short turns. What needs 50 ms doesn't wait for what needs 20 s.
- **The cache**, with the way in which something was proved. A proof that has to be done again begins with that.
- **Small lemmas.** `count_equal_write` takes 9 ms, and the loop that uses it no longer looks for it.
- **Bits for sets.** Which procedure reaches which, for 2,000 procedures: 2 seconds instead of no end.

- **Tables as what they are.** `accept_sizes` has 256 bytes and 12 runs of equal ones. Z3 got the 256 writes at every place where one is read, and some questions were 34 MB of text. Now it gets a search over the runs, and
  `decode_rune_in_bytes` takes 0.06 s instead of 5.8.
- **Permutations that know where they begin.** `a[i:j + 1]` was an array of its own, and nobody saw that the swap of two elements of `a` is one there too. A slow sort with `is_permutation(old(a[i:j + 1]), a[i:j + 1])` takes 1.2 s,
  and before it wasn't proved in 45.
- **Nodes that a tree doesn't look at.** With `visits` a rotation of a search tree takes 0.1 to 0.25 s, and one with parents and a sentinel 1.3 to 2.1 s. Before there was no answer in 20 s.
- **Preds that count are a `forall`.** They need no induction and no lemma. And what is said about neighbours is known for any two, so "`by_neighbours` is the same as `by_pairs`" takes 25 ms. Before it wasn't proved in 50 s.
- **A lemma about nodes asks for both heaps.** What a pred was asked about before a write is worth a try after it. `hand_on` went from 1.2 s to 0.2, and the repair after a deletion from more than 40 s to 2.
- **Explicit steps before automatic lemmas.** The 200 lemmas of the [rectangles](../playground/rectangles) take 1.44 s, and took 3.05.
- **Names as witnesses.** A lemma with `m := (a + b) / 2` for an `exists` takes 9 ms with every random number. Before it was 5 s or nothing.

## What didn't

- Smaller structs and other layouts, see [WHAT_DID_NOT_WORK.md](WHAT_DID_NOT_WORK.md).
- More time for everything, and more processes than cores.
- **The network that orders the strategies.** In December 328 checks took 0.48 s longer with it, and were 1.04 s faster without. A later comparison found no difference that could be measured. So there is no claim that it
  helps with speed.

## How to measure

- Nothing else may run, and `-cache:refresh` with a fresh `HOME`, or the last run helps this one.
- Compare all of `test/`. Another name for one variable can change a single theorem by a factor of ten, and below 5 % it's noise.
- `make release` first. A debug build is slower, and `make` only builds one of them.
