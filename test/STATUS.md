# Verification results

2027-01-02 · 244 units · **3653 declared propositions**

2631 proved, 5 trusted, 2 supposed, 519 wrong, 326 not proved, 170 not verified.

Outside `test/wrong`, 2,491 of 2,555 declarations proved (97.50%). Of these, 25 assume termination. The rate excluding those proofs is 96.52%. The denominator includes 6 trusted or supposed declarations.

The table includes 10 inferred lemmas and 16 imported results for 3679 rows in total. Imports can appear in more than one unit.

40 proofs assume termination. A proof can also depend on trusted clauses, axioms or finite floats. Use the JSON notes for each proof to inspect its assumptions.

**Wrong** means that a run of the code breaks a promise. **Wrong clause** means that a run breaks an invariant or an assertion, and nothing that the procedure promises. **Not proved** means the search was inconclusive. **Not verified** means the verifier could not check the code or specification. Trusted and supposed statements are assumptions. Found lemmas are inferred.

Each unit ran with `-all -cache:refresh -jobs:4 -budget:20000 -timeout:240 -json`. Each search counts elapsed time summed across active solver attempts. The timeout covers the proof phase of a unit.

Prover SHA-256 `cd0c1f9e1bccbf53b53fa6ee4b2d53214baf4df644eb3c5924e750ce13b88132`. Up to 2 units ran concurrently.

1 units seemed to have lost a proof, and ran once more alone. The better of both runs counts.

`test/language`.

## Incomplete runs and reporting errors

None.

## Units

| Unit | Rows | Proved | Trusted or supposed | Found | Wrong | Not proved, or a wrong clause | Not verified | Seconds |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `test/advent` | 54 | 54 | 0 | 0 | 0 | 0 | 0 | 17.64 |
| `test/binary_search.odin` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.28 |
| `test/boldo` | 16 | 13 | 1 | 0 | 0 | 2 | 0 | 6.74 |
| `test/collections` | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0.31 |
| `test/complex` | 17 | 17 | 0 | 0 | 0 | 0 | 0 | 1.29 |
| `test/constants` | 24 | 24 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/control_flow` | 34 | 34 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/dynamic_arrays` | 13 | 12 | 1 | 0 | 0 | 0 | 0 | 0.11 |
| `test/language` | 638 | 635 | 0 | 1 | 0 | 2 | 0 | 39.56 |
| `test/lists` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/logicgallery` | 80 | 80 | 0 | 0 | 0 | 0 | 0 | 0.80 |
| `test/maps` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0.07 |
| `test/max.odin` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.08 |
| `test/numbers` | 15 | 15 | 0 | 0 | 0 | 0 | 0 | 0.85 |
| `test/old_in_requires` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.34 |
| `test/outside` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/overview` | 21 | 21 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/places` | 33 | 33 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/primitive_recursion` | 158 | 158 | 0 | 0 | 0 | 0 | 0 | 5.94 |
| `test/prover` | 39 | 38 | 1 | 0 | 0 | 0 | 0 | 3.74 |
| `test/quantum_game` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/reals` | 24 | 23 | 1 | 0 | 0 | 0 | 0 | 0.44 |
| `test/recursion` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0.21 |
| `test/resolution` | 39 | 39 | 0 | 0 | 0 | 0 | 0 | 0.70 |
| `test/selection_sort.odin` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.40 |
| `test/selection_sort_permut.odin` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.31 |
| `test/self_formalisation` | 19 | 19 | 0 | 0 | 0 | 0 | 0 | 0.54 |
| `test/test.odin` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.20 |
| `test/toccata/WP_revisited` | 6 | 5 | 1 | 0 | 0 | 0 | 0 | 0.32 |
| `test/toccata/add_list` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/toccata/algo63` | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 0.78 |
| `test/toccata/algo64` | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 0.85 |
| `test/toccata/algo65` | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 0.73 |
| `test/toccata/all_distinct` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.16 |
| `test/toccata/alpha_beta` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.53 |
| `test/toccata/amortization` | 14 | 12 | 0 | 2 | 0 | 0 | 0 | 1.24 |
| `test/toccata/anagrammi` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.24 |
| `test/toccata/aqueue` | 12 | 5 | 0 | 7 | 0 | 0 | 0 | 1.36 |
| `test/toccata/arm` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0.85 |
| `test/toccata/array_max` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.29 |
| `test/toccata/array_most_frequent` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.12 |
| `test/toccata/array_of_list` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.24 |
| `test/toccata/assigning_meanings_to_programs` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.56 |
| `test/toccata/avl` | 21 | 21 | 0 | 0 | 0 | 0 | 0 | 4.50 |
| `test/toccata/balance` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 1.84 |
| `test/toccata/base64` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 2.06 |
| `test/toccata/bellman_ford` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 1.85 |
| `test/toccata/bfs` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1.68 |
| `test/toccata/bignum` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 1.29 |
| `test/toccata/binary_heaps` | 5 | 2 | 0 | 0 | 0 | 3 | 0 | 5.98 |
| `test/toccata/binary_multiplication` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1.27 |
| `test/toccata/binary_search` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 1.20 |
| `test/toccata/binary_sort` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.42 |
| `test/toccata/binary_sqrt` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.66 |
| `test/toccata/binomial` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 3.96 |
| `test/toccata/binomial_heap` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 4.60 |
| `test/toccata/bit_fields` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1.36 |
| `test/toccata/bitcount` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0.66 |
| `test/toccata/bitwalker` | 10 | 7 | 0 | 0 | 0 | 3 | 0 | 11.69 |
| `test/toccata/braun_trees` | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 1.61 |
| `test/toccata/bresenham` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.29 |
| `test/toccata/bubble_sort` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/toccata/checking_a_large_routine` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2.72 |
| `test/toccata/coincidence_count` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1.36 |
| `test/toccata/coincidence_count_list` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/toccata/colis` | 54 | 52 | 2 | 0 | 0 | 0 | 0 | 6.63 |
| `test/toccata/combinators` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0.26 |
| `test/toccata/conjugate` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.38 |
| `test/toccata/counting_sort` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 1.53 |
| `test/toccata/cubic_root` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1.08 |
| `test/toccata/cursor_examples` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0.55 |
| `test/toccata/decrease1` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 1.23 |
| `test/toccata/defunctionalization` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0.18 |
| `test/toccata/dfa_example` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.10 |
| `test/toccata/dfs` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.32 |
| `test/toccata/dijkstra` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 1.53 |
| `test/toccata/disamb` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.58 |
| `test/toccata/division` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.89 |
| `test/toccata/double_wp` | 8 | 6 | 0 | 0 | 0 | 2 | 0 | 6.67 |
| `test/toccata/duplets` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 3.84 |
| `test/toccata/dyck` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.12 |
| `test/toccata/edit_distance` | 5 | 4 | 0 | 0 | 0 | 1 | 0 | 5.55 |
| `test/toccata/equality_up_to_spaces` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1.16 |
| `test/toccata/esterel` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.41 |
| `test/toccata/euler001` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/toccata/euler002` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0.75 |
| `test/toccata/euler011` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 1.53 |
| `test/toccata/euler_sieve` | 25 | 23 | 0 | 0 | 0 | 2 | 0 | 9.82 |
| `test/toccata/ewd673` | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0.12 |
| `test/toccata/f_puzzle` | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 0.48 |
| `test/toccata/fact` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1.85 |
| `test/toccata/fenwick` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 1.48 |
| `test/toccata/fib_memo` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/toccata/fibonacci` | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 2.83 |
| `test/toccata/fill` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/find` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.22 |
| `test/toccata/finite_tarski` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/flag` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.85 |
| `test/toccata/flag2` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1.34 |
| `test/toccata/flexible_arrays` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.48 |
| `test/toccata/foveoos11_challenge1` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/toccata/foveoos11_challenge2` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.10 |
| `test/toccata/foveoos11_challenge3` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1.78 |
| `test/toccata/gcd` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 1.50 |
| `test/toccata/gcd_bezout` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/toccata/generate_all_trees` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.35 |
| `test/toccata/gnome_sort` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.71 |
| `test/toccata/hash_table` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0.19 |
| `test/toccata/hoare` | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 1.17 |
| `test/toccata/huffman_with_two_queues` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.21 |
| `test/toccata/i_cant_believe_it_can_sort` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.10 |
| `test/toccata/induction` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0.67 |
| `test/toccata/infinity_of_primes` | 2 | 1 | 0 | 0 | 0 | 1 | 0 | 23.43 |
| `test/toccata/insertion_sort` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/toccata/insertion_sort_list` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/inverse_in_place` | 1 | 0 | 0 | 0 | 0 | 1 | 0 | 11.22 |
| `test/toccata/isqrt` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.66 |
| `test/toccata/isqrt_von_neumann` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.90 |
| `test/toccata/just_join` | 17 | 17 | 0 | 0 | 0 | 0 | 0 | 0.72 |
| `test/toccata/kleene_algebra` | 25 | 23 | 0 | 0 | 0 | 2 | 0 | 14.93 |
| `test/toccata/kmp` | 6 | 5 | 0 | 0 | 0 | 1 | 0 | 9.21 |
| `test/toccata/knuth_prime_numbers` | 4 | 1 | 0 | 0 | 0 | 3 | 0 | 13.81 |
| `test/toccata/koda_ruskey` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.35 |
| `test/toccata/largest_prime_factor` | 2 | 0 | 0 | 0 | 0 | 2 | 0 | 7.93 |
| `test/toccata/leftist_heap` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0.34 |
| `test/toccata/linked_list_rev` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/list_removal` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/toccata/log_sum_exp` | 10 | 7 | 3 | 0 | 0 | 0 | 0 | 3.84 |
| `test/toccata/longest_increasing_subsequence` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/max_matrix` | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 2.44 |
| `test/toccata/maximum_subarray` | 15 | 13 | 0 | 0 | 0 | 2 | 0 | 6.84 |
| `test/toccata/mccarthy` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.28 |
| `test/toccata/mergesort_array` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0.59 |
| `test/toccata/mergesort_list` | 17 | 17 | 0 | 0 | 0 | 0 | 0 | 0.74 |
| `test/toccata/mergesort_queue` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0.39 |
| `test/toccata/mex` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.69 |
| `test/toccata/min_max` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.26 |
| `test/toccata/mjrty` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1.23 |
| `test/toccata/muller` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.53 |
| `test/toccata/multiprecision` | 25 | 23 | 2 | 0 | 0 | 0 | 0 | 5.87 |
| `test/toccata/mutual_recursion` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/toccata/my_cosine` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/toccata/nistonacci` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.14 |
| `test/toccata/optimal_replay` | 2 | 0 | 0 | 0 | 0 | 2 | 0 | 5.29 |
| `test/toccata/pairing_heap` | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 0.29 |
| `test/toccata/pairing_heap_bin` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0.39 |
| `test/toccata/pancake_sorting` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/toccata/path_resolution` | 17 | 17 | 0 | 0 | 0 | 0 | 0 | 1.12 |
| `test/toccata/patience` | 5 | 4 | 0 | 0 | 0 | 1 | 0 | 2.36 |
| `test/toccata/pigeonhole` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.12 |
| `test/toccata/power` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 1.18 |
| `test/toccata/proper_cuts` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.10 |
| `test/toccata/queens` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 2.11 |
| `test/toccata/queens_bv` | 2 | 0 | 0 | 0 | 0 | 2 | 0 | 8.18 |
| `test/toccata/queue_two_lists` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/toccata/quicksort` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 2.38 |
| `test/toccata/random_access_list` | 18 | 12 | 0 | 0 | 0 | 6 | 0 | 27.29 |
| `test/toccata/registers` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 1.41 |
| `test/toccata/relabel` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.19 |
| `test/toccata/remove_duplicate` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.97 |
| `test/toccata/remove_duplicate_hash` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.39 |
| `test/toccata/residual` | 9 | 6 | 0 | 0 | 0 | 3 | 0 | 2.52 |
| `test/toccata/resizable_array` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.20 |
| `test/toccata/rightmostbittrick` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1.57 |
| `test/toccata/ring_buffer` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.14 |
| `test/toccata/ropes` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0.93 |
| `test/toccata/same_fringe` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.37 |
| `test/toccata/schorr_waite` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/toccata/schorr_waite_via_recursion` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.14 |
| `test/toccata/schorr_waite_with_ghost_monitor` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.10 |
| `test/toccata/selection_sort` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.21 |
| `test/toccata/sf` | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 3.39 |
| `test/toccata/sieve` | 2 | 1 | 0 | 0 | 0 | 1 | 0 | 17.30 |
| `test/toccata/skew_heaps` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.58 |
| `test/toccata/snapshotable_trees` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0.19 |
| `test/toccata/sorted_list` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.16 |
| `test/toccata/space_saving` | 4 | 3 | 0 | 0 | 0 | 1 | 0 | 7.20 |
| `test/toccata/split_string` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/sterbenz` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.10 |
| `test/toccata/string_hex_encoding` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0.26 |
| `test/toccata/string_search` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.40 |
| `test/toccata/subsequence` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.08 |
| `test/toccata/sudoku` | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 2.72 |
| `test/toccata/sudoku2` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.30 |
| `test/toccata/sumrange` | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0.50 |
| `test/toccata/symbolic` | 28 | 27 | 1 | 0 | 0 | 0 | 0 | 2.62 |
| `test/toccata/there_and_back_again` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.21 |
| `test/toccata/three_idem_ring` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.83 |
| `test/toccata/topological_sorting` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.20 |
| `test/toccata/tortoise_and_hare` | 3 | 1 | 0 | 0 | 0 | 2 | 0 | 9.79 |
| `test/toccata/tower_of_hanoi` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0.16 |
| `test/toccata/toy_compiler` | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0.41 |
| `test/toccata/tree_height` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.33 |
| `test/toccata/tree_max` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.09 |
| `test/toccata/tree_of_array` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 2.73 |
| `test/toccata/tree_of_list` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/toccata/unraveling_a_card_trick` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/toccata/vacid_0_binary_heaps` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.94 |
| `test/toccata/vacid_0_build_maze` | 6 | 5 | 1 | 0 | 0 | 0 | 0 | 0.32 |
| `test/toccata/vacid_0_red_black_trees` | 26 | 26 | 0 | 0 | 0 | 0 | 0 | 0.83 |
| `test/toccata/vacid_0_sparse_array` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.12 |
| `test/toccata/verifythis_2015_dancing_links` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.14 |
| `test/toccata/verifythis_2015_parallel_gcd` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/verifythis_2015_relaxed_prefix` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.14 |
| `test/toccata/verifythis_2016_matrix_multiplication` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.47 |
| `test/toccata/verifythis_2016_tree_traversal` | 5 | 3 | 0 | 0 | 0 | 2 | 0 | 12.11 |
| `test/toccata/verifythis_2017_maximum_sum_submatrix` | 2 | 1 | 0 | 0 | 0 | 1 | 0 | 8.08 |
| `test/toccata/verifythis_2017_odd_even_sort_rearranging` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 1.70 |
| `test/toccata/verifythis_2017_odd_even_transposition_sort` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 1.47 |
| `test/toccata/verifythis_2017_pair_insertion_sort` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.38 |
| `test/toccata/verifythis_2017_tree_buffer` | 15 | 15 | 0 | 0 | 0 | 0 | 0 | 0.26 |
| `test/toccata/verifythis_2018_array_based_queuing_lock_1` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/toccata/verifythis_2018_array_based_queuing_lock_2` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0.12 |
| `test/toccata/verifythis_2018_le_rouge_et_le_noir_1` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/toccata/verifythis_2018_le_rouge_et_le_noir_2` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.17 |
| `test/toccata/verifythis_2018_mind_the_gap_1` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.14 |
| `test/toccata/verifythis_2018_mind_the_gap_2` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/toccata/verifythis_2018_register_allocation` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0.71 |
| `test/toccata/verifythis_2019_cartesian_trees` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0.53 |
| `test/toccata/verifythis_2019_ghc_sort` | 6 | 5 | 0 | 0 | 0 | 1 | 0 | 16.52 |
| `test/toccata/verifythis_2021_dll_to_bst` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.11 |
| `test/toccata/verifythis_2021_lexicographic_permutations_1` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.21 |
| `test/toccata/verifythis_2021_lexicographic_permutations_2` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 1.16 |
| `test/toccata/verifythis_2021_shearsort` | 12 | 9 | 0 | 0 | 0 | 3 | 0 | 25.25 |
| `test/toccata/verifythis_2021_shearsort_modified` | 12 | 9 | 0 | 0 | 0 | 3 | 0 | 25.58 |
| `test/toccata/verifythis_2024_challenge0` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0.24 |
| `test/toccata/verifythis_2024_challenge1` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 1.01 |
| `test/toccata/verifythis_PrefixSumRec` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0.52 |
| `test/toccata/verifythis_fm2012_LRS` | 9 | 7 | 0 | 0 | 0 | 2 | 0 | 8.49 |
| `test/toccata/verifythis_fm2012_treedel` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.13 |
| `test/toccata/vstte10_inverting` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0.32 |
| `test/toccata/vstte10_max_sum` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.16 |
| `test/toccata/vstte10_queens` | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0.84 |
| `test/toccata/vstte10_search_list` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0.14 |
| `test/toccata/vstte12_two_way_sort` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.09 |
| `test/toccata/warshall_algorithm` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2.35 |
| `test/toccata/white_and_black_balls` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.07 |
| `test/toccata/word_common_factor` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.22 |
| `test/toccata/wrap_lines` | 3 | 2 | 0 | 0 | 0 | 1 | 0 | 5.32 |
| `test/together` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0.42 |
| `test/two_sum.odin` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0.15 |
| `test/when` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0.07 |
| `test/why3` | 27 | 27 | 0 | 0 | 0 | 0 | 0 | 6.84 |
| `test/wrong` | 1098 | 140 | 1 | 0 | 519 | 268 | 170 | 174.80 |

## Assumptions and conditional results

- `absolute` (test/boldo/average_c/average_c.odin 13) — **proved** — if no float is NaN or infinite
- `average` (test/boldo/average_c/average_c.odin 21) — **proved** — if no float is NaN or infinite
- `absolute` (test/boldo/average_s/average_s.odin 12) — **proved** — if no float is NaN or infinite
- `average` (test/boldo/average_s/average_s.odin 20) — **proved** — if no float is NaN or infinite
- `factors` (test/boldo/triangle/triangle.odin 24) — **proved** — if no float is NaN or infinite
- `triangle` (test/boldo/triangle/triangle.odin 32) — **proved** — trusting sqrt_f64
- `of_floats` (test/complex/complex.odin 45) — **proved** — if no float is NaN or infinite
- `with_literal` (test/complex/complex.odin 9) — **proved** — if no float is NaN or infinite
- `quotient_of` (test/complex/complex.odin 23) — **proved** — if no float is NaN or infinite
- `wider` (test/complex/complex.odin 26) — **proved** — if no float is NaN or infinite
- `sorted` (test/dynamic_arrays/dynamic_arrays.odin 62) — **proved** — trusting sort
- `largest_f64` (test/language/generic_inside/generic_inside.odin 52) — **proved** — if no float is NaN or infinite
- `reverse` (test/language/heap_nodes/changed_trees/changed_trees.odin 68) — **proved** — if it terminates
- `passed` (test/language/memory/memory.odin 61) — **proved** — if no float is NaN or infinite
- `forever` (test/language/never_returning/never_returning.odin 20) — **proved** — if it terminates
- `positive` (test/language/never_returning/never_returning.odin 23) — **proved** — if it terminates
- `insert_fixup` (test/language/heap_nodes/red_black_colors/red_black_colors.odin 286) — **proved** — if it terminates
- `erase_fixup` (test/language/heap_nodes/red_black_colors/red_black_colors.odin 564) — **proved** — if it terminates
- `of_first_ones` (test/language/package_variables/preds.odin 43) — **proved** — if nobody changes first_ones
- `of_table` (test/language/package_variables/state.odin 58) — **proved** — if nobody changes table
- `limit_of` (test/language/package_variables/state.odin 61) — **proved** — if nobody changes limit
- `name_of` (test/language/package_variables/state.odin 161) — **proved** — if nobody changes name
- `shifted` (test/language/package_variables/state.odin 171) — **proved** — if nobody changes big
- `twice_if_positive` (test/language/procedures/unknown.odin 114) — **proved** — if 'f' ends and changes nothing
- `apply` (test/language/procedures/unknown.odin 133) — **proved** — if 'f' isn't nil, if 'f' ends and changes nothing
- `bounded_has_limit` (test/language/types/limits/limits.1prover 28) — **proved** — relying on the axiom cauchy_has_limit
- `half` (test/language/types/types.odin 38) — **proved** — if no float is NaN or infinite
- `half_wide` (test/language/types/types.odin 42) — **proved** — if no float is NaN or infinite
- `close` (test/language/types/types.odin 55) — **proved** — if no float is NaN or infinite
- `complex_sum` (test/language/types/types.odin 99) — **proved** — if no float is NaN or infinite
- `twice_conjugated` (test/language/types/types.odin 105) — **proved** — if no float is NaN or infinite
- `scaled` (test/language/types/types.odin 108) — **proved** — if no float is NaN or infinite
- `doubled` (test/numbers/enums_and_literals.odin 28) — **proved** — if no float is NaN or infinite
- `skolemize` (test/prover/prover.odin 291) — **proved** — relying on the axiom choice
- `prepare` (test/prover/prover.odin 346) — **proved** — relying on the axiom choice
- `resolve` (test/prover/prover.odin 409) — **proved** — if it terminates
- `resolve_all` (test/prover/prover.odin 433) — **proved** — if it terminates
- `bind` (test/prover/prover.odin 463) — **proved** — if it terminates
- `unify` (test/prover/prover.odin 475) — **proved** — if it terminates
- `unify_all` (test/prover/prover.odin 498) — **proved** — if it terminates
- `avoid` (test/prover/prover.odin 595) — **proved** — if it terminates
- `all_avoided` (test/prover/prover.odin 603) — **proved** — if it terminates
- `avoid_repeating` (test/prover/prover.odin 612) — **proved** — if it terminates
- `avoid_on_branch` (test/prover/prover.odin 620) — **proved** — if it terminates
- `decompose` (test/prover/prover.odin 644) — **proved** — if it terminates
- `add_literal` (test/prover/prover.odin 670) — **proved** — if it terminates
- `close_leaf` (test/prover/prover.odin 688) — **proved** — if it terminates
- `continue_with` (test/prover/prover.odin 714) — **proved** — if it terminates
- `extend_branch` (test/prover/prover.odin 730) — **proved** — if it terminates
- `close_by_branch` (test/prover/prover.odin 741) — **proved** — if it terminates
- `select_formula` (test/prover/prover.odin 763) — **proved** — if it terminates
- `refute` (test/prover/prover.odin 782) — **proved** — if it terminates, relying on the axiom choice
- `choice` (test/prover/prover.odin 91) — **supposed** — assumed by declaration
- `itself` (test/reals/only_numbers.odin 7) — **proved** — if no float is NaN or infinite
- `not_less` (test/reals/only_numbers.odin 14) — **proved** — if no float is NaN or infinite
- `used_for_any_float` (test/reals/only_numbers.odin 21) — **proved** — if no float is NaN or infinite
- `size_of` (test/reals/only_numbers.odin 34) — **proved** — if no float is NaN or infinite
- `echo` (test/reals/only_numbers.odin 69) — **proved** — if no float is NaN or infinite
- `add` (test/reals/reals.odin 17) — **proved** — if no float is NaN or infinite
- `multiply` (test/reals/reals.odin 25) — **proved** — if no float is NaN or infinite
- `total` (test/reals/reals.odin 54) — **proved** — if no float is NaN or infinite
- `root` (test/reals/reals.odin 86) — **proved** — if no float is NaN or infinite, trusting sqrt_f64
- `wp_is_sound` (test/toccata/WP_revisited/WP_revisited.odin 327) — **trusted** — without a proof
- `random` (test/toccata/algo63/algo63.odin 25) — **proved** — trusting int_range
- `partition` (test/toccata/algo63/algo63.odin 42) — **proved** — trusting int_range
- `random` (test/toccata/algo64/algo64.odin 25) — **proved** — trusting int_range
- `partition` (test/toccata/algo64/algo64.odin 38) — **proved** — trusting int_range
- `quicksort` (test/toccata/algo64/algo64.odin 69) — **proved** — trusting int_range
- `qs` (test/toccata/algo64/algo64.odin 81) — **proved** — trusting int_range
- `random` (test/toccata/algo65/algo65.odin 26) — **proved** — trusting int_range
- `partition` (test/toccata/algo65/algo65.odin 39) — **proved** — trusting int_range
- `find` (test/toccata/algo65/algo65.odin 72) — **proved** — trusting int_range
- `path_l2_exit` (test/toccata/arm/arm.odin 100) — **proved** — if no ensure stops it in path_l2_exit
- `one_more` (test/toccata/colis/colis.odin 634) — **proved** — trusting run_builtin, split
- `more` (test/toccata/colis/colis.odin 644) — **proved** — trusting run_builtin, split
- `one_result_at` (test/toccata/colis/colis.odin 654) — **proved** — trusting run_builtin, split
- `one_result` (test/toccata/colis/colis.odin 664) — **proved** — trusting run_builtin, split
- `never_nothing` (test/toccata/colis/colis.odin 674) — **proved** — trusting run_builtin, split
- `not_works` (test/toccata/colis/colis.odin 688) — **proved** — trusting run_builtin, split
- `not_comes_from` (test/toccata/colis/colis.odin 696) — **proved** — trusting run_builtin, split
- `not_never_fails` (test/toccata/colis/colis.odin 703) — **proved** — together with not_from_three, not_not_not, process_in_process, three_and_from_left and 8 more, trusting run_builtin, split
- `not_not_not` (test/toccata/colis/colis.odin 708) — **proved** — together with not_from_three, not_never_fails, process_in_process, three_and_from_left and 8 more, trusting run_builtin, split
- `not_from_three` (test/toccata/colis/colis.odin 715) — **proved** — together with not_never_fails, not_not_not, process_in_process, three_and_from_left and 8 more, trusting run_builtin, split
- `and_true` (test/toccata/colis/colis.odin 721) — **proved** — trusting run_builtin, split
- `and_false` (test/toccata/colis/colis.odin 726) — **proved** — trusting run_builtin, split
- `and_leaves` (test/toccata/colis/colis.odin 732) — **proved** — trusting run_builtin, split
- `and_comes_from` (test/toccata/colis/colis.odin 737) — **proved** — trusting run_builtin, split
- `or_true` (test/toccata/colis/colis.odin 745) — **proved** — trusting run_builtin, split
- `or_false` (test/toccata/colis/colis.odin 751) — **proved** — trusting run_builtin, split
- `or_leaves` (test/toccata/colis/colis.odin 756) — **proved** — trusting run_builtin, split
- `or_comes_from` (test/toccata/colis/colis.odin 761) — **proved** — trusting run_builtin, split
- `three_and_stops` (test/toccata/colis/colis.odin 778) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `three_and_goes_on` (test/toccata/colis/colis.odin 786) — **proved** — trusting run_builtin, split
- `three_and_from_left` (test/toccata/colis/colis.odin 794) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `three_and_from_right` (test/toccata/colis/colis.odin 802) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `three_and_to_left` (test/toccata/colis/colis.odin 810) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `three_and_to_right` (test/toccata/colis/colis.odin 820) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `and_and` (test/toccata/colis/colis.odin 830) — **proved** — trusting run_builtin, split
- `three_or_stops` (test/toccata/colis/colis.odin 849) — **proved** — trusting run_builtin, split
- `three_or_goes_on` (test/toccata/colis/colis.odin 857) — **proved** — trusting run_builtin, split
- `three_or_from_left` (test/toccata/colis/colis.odin 865) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `three_or_from_right` (test/toccata/colis/colis.odin 873) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `three_or_to_left` (test/toccata/colis/colis.odin 881) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `three_or_to_right` (test/toccata/colis/colis.odin 891) — **proved** — together with not_from_three, not_never_fails, not_not_not, process_in_process and 8 more, trusting run_builtin, split
- `or_or` (test/toccata/colis/colis.odin 901) — **proved** — trusting run_builtin, split
- `pipe_works` (test/toccata/colis/colis.odin 910) — **proved** — trusting run_builtin, split
- `pipe_comes_from` (test/toccata/colis/colis.odin 915) — **proved** — trusting run_builtin, split
- `pipe_to_the_right` (test/toccata/colis/colis.odin 921) — **proved** — trusting run_builtin, split
- `pipe_to_the_left` (test/toccata/colis/colis.odin 928) — **proved** — trusting run_builtin, split
- `process_in_process` (test/toccata/colis/colis.odin 935) — **proved** — together with not_from_three, not_never_fails, not_not_not, three_and_from_left and 8 more, trusting run_builtin, split
- `split` (test/toccata/colis/colis.odin 332) — **trusted** — without a proof
- `run_builtin` (test/toccata/colis/colis.odin 342) — **trusted** — without a proof
- `run` (test/toccata/colis/colis.odin 364) — **proved** — trusting run_builtin, split
- `run_call` (test/toccata/colis/colis.odin 470) — **proved** — trusting run_builtin, split
- `run_loop` (test/toccata/colis/colis.odin 500) — **proved** — trusting run_builtin, split
- `run_text` (test/toccata/colis/colis.odin 544) — **proved** — trusting run_builtin, split
- `run_words` (test/toccata/colis/colis.odin 582) — **proved** — trusting run_builtin, split
- `run_program` (test/toccata/colis/colis.odin 976) — **proved** — trusting run_builtin, split
- `value_of` (test/toccata/combinators/combinators.odin 49) — **proved** — if it terminates
- `compile_condition` (test/toccata/double_wp/double_wp.odin 151) — **proved** — if no ensure stops it in compile_condition
- `s` (test/toccata/ewd673/ewd673.odin 11) — **proved** — trusting int_max
- `is_at_least` (test/toccata/f_puzzle/f_puzzle.1prover 16) — **proved** — relying on the axiom f_grows
- `is_monotonic` (test/toccata/f_puzzle/f_puzzle.1prover 18) — **proved** — relying on the axiom f_grows
- `f_is_n` (test/toccata/f_puzzle/f_puzzle.1prover 20) — **proved** — relying on the axiom f_grows
- `f_grows` (test/toccata/f_puzzle/f_puzzle.1prover 14) — **supposed** — assumed by declaration
- `partition` (test/toccata/hoare/hoare.odin 17) — **proved** — trusting int_range
- `quicksort` (test/toccata/hoare/hoare.odin 44) — **proved** — trusting int_range
- `find` (test/toccata/hoare/hoare.odin 58) — **proved** — trusting int_range
- `sum_of` (test/toccata/log_sum_exp/log_sum_exp.odin 33) — **proved** — if no float is NaN or infinite
- `sum_of_exp` (test/toccata/log_sum_exp/log_sum_exp.odin 41) — **proved** — if no float is NaN or infinite, trusting exp_f64
- `log_sum_exp` (test/toccata/log_sum_exp/log_sum_exp.odin 50) — **proved** — if no float is NaN or infinite, trusting exp_f64, ln_f64
- `gaussian` (test/toccata/log_sum_exp/log_sum_exp.odin 66) — **proved** — if no float is NaN or infinite, trusting exp_f64
- `density` (test/toccata/log_sum_exp/log_sum_exp.odin 73) — **proved** — if no float is NaN or infinite, trusting exp_f64
- `log_density` (test/toccata/log_sum_exp/log_sum_exp.odin 106) — **proved** — if no float is NaN or infinite, trusting exp_f64, log2_f64
- `slse` (test/toccata/log_sum_exp/log_sum_exp.odin 113) — **proved** — if no float is NaN or infinite, trusting exp_f64, log2_f64
- `div_limb` (test/toccata/multiprecision/div.odin 8) — **proved** — trusting div_u64
- `mul_limb` (test/toccata/multiprecision/mul.odin 8) — **proved** — trusting mul_u64
- `add_mul_limb` (test/toccata/multiprecision/mul.odin 21) — **proved** — trusting mul_u64
- `sub_mul_limb` (test/toccata/multiprecision/mul.odin 35) — **proved** — trusting mul_u64
- `mul` (test/toccata/multiprecision/mul.odin 49) — **proved** — trusting mul_u64
- `mul_signed` (test/toccata/multiprecision/signed.odin 22) — **proved** — trusting mul_u64
- `change_at` (test/toccata/random_access_list/random_access_list.odin 281) — **proved** — if 'f' isn't nil, if 'f' ends and changes nothing
- `going_down` (test/toccata/random_access_list/random_access_list.odin 298) — **proved** — if 'f' isn't nil, if 'f' ends and changes nothing
- `compile` (test/toccata/registers/registers.odin 120) — **proved** — if no ensure stops it in compile
- `needed` (test/toccata/registers/registers.odin 154) — **proved** — if no ensure stops it in needed
- `compile_best` (test/toccata/registers/registers.odin 171) — **proved** — if no ensure stops it in needed
- `run` (test/toccata/symbolic/symbolic.odin 171) — **proved** — if it terminates
- `assigned` (test/toccata/symbolic/symbolic.odin 490) — **proved** — if no ensure stops it in assigned
- `is_possible` (test/toccata/symbolic/symbolic.odin 515) — **trusted** — without a proof
- `explore` (test/toccata/symbolic/symbolic.odin 551) — **proved** — trusting is_possible, if no ensure stops it in assigned
- `explore_all` (test/toccata/symbolic/symbolic.odin 591) — **proved** — trusting is_possible, if no ensure stops it in assigned
- `explore_loop` (test/toccata/symbolic/symbolic.odin 604) — **proved** — trusting is_possible, if no ensure stops it in assigned
- `explore_loop_all` (test/toccata/symbolic/symbolic.odin 629) — **proved** — trusting is_possible, if no ensure stops it in assigned
- `rand_below` (test/toccata/vacid_0_build_maze/vacid_0_build_maze.odin 97) — **proved** — trusting int_range
- `build_maze` (test/toccata/vacid_0_build_maze/vacid_0_build_maze.odin 110) — **proved** — if it terminates, trusting int_range
- `even_is_right` (test/together/together.1prover 8) — **proved** — together with odd_is_right
- `odd_is_right` (test/together/together.1prover 9) — **proved** — together with even_is_right
- `not_more` (test/together/together.1prover 30) — **proved** — together with not_more_of
- `not_more_of` (test/together/together.1prover 31) — **proved** — together with not_more
- `twice` (test/together/together.1prover 42) — **proved** — together with all_twice
- `all_twice` (test/together/together.1prover 43) — **proved** — together with twice
- `here` (test/together/together.1prover 47) — **proved** — together with there
- `there` (test/together/together.1prover 48) — **proved** — together with here
- `step` (test/wrong/language/lost_lemmas/lost_lemmas.odin 12) — **trusted** — without a proof
- `forever` (test/wrong/language/never_returning/never_returning.odin 32) — **proved** — if it terminates
- `apply` (test/wrong/language/procedures/procedures.odin 37) — **proved** — if 'f' isn't nil, if 'f' ends and changes nothing
- `step` (test/wrong/language/procedures/unknown.odin 102) — **proved** — if 's.f' ends and changes nothing
- `apply_any` (test/wrong/language/procedures/unknown.odin 331) — **proved** — if 'f' isn't nil, if 'f' ends and changes nothing
- `any_step` (test/wrong/language/procedures/unknown.odin 335) — **proved** — if 's.f' ends and changes nothing
- `same1` (test/wrong/circles.odin 6) — **proved** — if it terminates
- `same2` (test/wrong/circles.odin 8) — **proved** — if it terminates
- `down` (test/wrong/circles.odin 13) — **proved** — if it terminates
- `up` (test/wrong/circles.odin 16) — **proved** — if it terminates
- `turn1` (test/wrong/circles.odin 21) — **proved** — if it terminates
- `turn2` (test/wrong/circles.odin 24) — **proved** — if it terminates
- `three1` (test/wrong/circles.odin 29) — **proved** — if it terminates
- `three2` (test/wrong/circles.odin 32) — **proved** — if it terminates
- `three3` (test/wrong/circles.odin 35) — **proved** — if it terminates
- `said` (test/wrong/circles.odin 41) — **proved** — if it terminates
- `unsaid` (test/wrong/circles.odin 44) — **proved** — if it terminates
- `swap1` (test/wrong/circles.odin 49) — **proved** — if it terminates
- `swap2` (test/wrong/circles.odin 52) — **proved** — if it terminates
- `swap3` (test/wrong/circles.odin 55) — **proved** — if it terminates

## Refusals

A documented refusal counts toward coverage. It establishes no proof.
The [negative controls](wrong/FRICTIONS.md) are listed separately below.

### `test/boldo`

- `malcolm1` (test/boldo/malcolm/malcolm.odin 10) — **not proved** — maybe the return breaks 'ensures result == 2'
- `dekker` (test/boldo/dekker/dekker.odin 12) — **not proved** — maybe the return breaks 'ensures #Real(x*y == xy + result)'

### `test/language`

- `sort` (test/language/clauses/clauses.odin 45) — **not proved** — maybe the return breaks 'ensures is_sorted(a)'
- `gcd` (test/language/clauses/clauses.odin 92) — **not proved** — search budget exhausted

### `test/toccata/binary_heaps`

- `extract_min` (test/toccata/binary_heaps/heap.odin 53) — **not proved** — search budget exhausted
- `heap_sort` (test/toccata/binary_heaps/heap_sort.odin 6) — **not proved** — without extract_min
- `test_harness` (test/toccata/binary_heaps/heap_sort.odin 24) — **not proved** — without heap_sort

### `test/toccata/bitwalker`

- `peek` (test/toccata/bitwalker/bitwalker.odin 92) — **not proved** — search budget exhausted
- `peekthenpoke` (test/toccata/bitwalker/bitwalker.odin 139) — **not proved** — maybe the return breaks 'ensures peek(start, width, addr) == peek(start, width, old(addr))'
- `pokethenpeek` (test/toccata/bitwalker/bitwalker.odin 150) — **not proved** — maybe the return breaks 'ensures (width == 64 || value >> uint(width) == 0) ==> result == value'

### `test/toccata/double_wp`

- `compile` (test/toccata/double_wp/double_wp.odin 198) — **not proved** — search budget exhausted
- `compile_program` (test/toccata/double_wp/double_wp.odin 223) — **not proved** — without compile

### `test/toccata/edit_distance`

- `distance` (test/toccata/edit_distance/edit_distance.odin 30) — **not proved** — search budget exhausted

### `test/toccata/euler_sieve`

- `cross_out` (test/toccata/euler_sieve/euler_sieve.odin 96) — **not proved** — search budget exhausted
- `euler_sieve` (test/toccata/euler_sieve/euler_sieve.odin 213) — **not proved** — without cross_out

### `test/toccata/infinity_of_primes`

- `infinity_of_primes` (test/toccata/infinity_of_primes/infinity_of_primes.odin 37) — **not proved** — maybe 'invariant x >= 1' isn't kept by an iteration

### `test/toccata/inverse_in_place`

- `inverse_in_place` (test/toccata/inverse_in_place/inverse_in_place.odin 36) — **not proved** — maybe 'invariant i <= m' doesn't hold before the loop

### `test/toccata/kleene_algebra`

- `star_unfold_left` (test/toccata/kleene_algebra/kleene_algebra.odin 505) — **not proved** — search budget exhausted
- `star_unfold_right` (test/toccata/kleene_algebra/kleene_algebra.odin 515) — **not proved** — search budget exhausted

### `test/toccata/kmp`

- `kmp` (test/toccata/kmp/kmp.odin 96) — **not proved** — maybe 'invariant forall k in 0..<i - j :: !matches(a, k, p, 0, m)' isn't kept by an iteration

### `test/toccata/knuth_prime_numbers`

- `bertrand_postulate` (test/toccata/knuth_prime_numbers/knuth_prime_numbers.odin 33) — **not proved** — maybe what it says isn't always true
- `test` (test/toccata/knuth_prime_numbers/knuth_prime_numbers.odin 59) — **not proved** — search budget exhausted
- `prime_numbers` (test/toccata/knuth_prime_numbers/knuth_prime_numbers.odin 73) — **not proved** — search budget exhausted

### `test/toccata/largest_prime_factor`

- `smallest_divisor` (test/toccata/largest_prime_factor/largest_prime_factor.odin 38) — **not proved** — maybe the call of smallest_divisor breaks its 'requires forall i in 2..<d :: !divides(i, n)'
- `largest_prime_factor` (test/toccata/largest_prime_factor/largest_prime_factor.odin 54) — **not proved** — search budget exhausted

### `test/toccata/maximum_subarray`

- `algo3` (test/toccata/maximum_subarray/maximum_subarray.odin 196) — **not proved** — search budget exhausted
- `algo3_top` (test/toccata/maximum_subarray/maximum_subarray.odin 255) — **not proved** — without algo3

### `test/toccata/optimal_replay`

- `distance_all` (test/toccata/optimal_replay/optimal_replay.odin 33) — **not proved** — search budget exhausted
- `replay` (test/toccata/optimal_replay/optimal_replay.odin 69) — **not proved** — without distance_all

### `test/toccata/patience`

- `play_game` (test/toccata/patience/patience.odin 122) — **not proved** — maybe the return breaks 'ensures forall s: ^Cards :: increasing(s) && subsequence(s, input) ==> pile_length(s) <= count_piles(result)'

### `test/toccata/queens_bv`

- `t` (test/toccata/queens_bv/queens_bv.odin 51) — **not proved** — maybe 'invariant f >= 0' isn't kept by an iteration
- `queens` (test/toccata/queens_bv/queens_bv.odin 76) — **not proved** — maybe the return breaks 'ensures result <= 1 << 24'

### `test/toccata/random_access_list`

- `lookup` (test/toccata/random_access_list/random_access_list.odin 201) — **not proved** — search budget exhausted
- `value_at` (test/toccata/random_access_list/random_access_list.odin 216) — **not proved** — maybe the call of lookup breaks its 'requires i < sized(l)'
- `tail` (test/toccata/random_access_list/random_access_list.odin 226) — **not proved** — search budget exhausted
- `update` (test/toccata/random_access_list/random_access_list.odin 240) — **not proved** — search budget exhausted
- `update_value` (test/toccata/random_access_list/random_access_list.odin 258) — **not proved** — search budget exhausted
- `fupdate` (test/toccata/random_access_list/random_access_list.odin 312) — **not proved** — search budget exhausted

### `test/toccata/residual`

- `accepts_epsilon` (test/toccata/residual/residual.odin 107) — **not proved** — maybe the return breaks 'ensures forall w: string, from: Zahl :: result == mem_r(w, from, from, r)'
- `residual` (test/toccata/residual/residual.odin 132) — **not proved** — maybe the return breaks 'ensures forall w: string :: mem_w(w, result) == mem_first(c, w, r)'
- `decide_mem` (test/toccata/residual/residual.odin 163) — **not proved** — maybe 'invariant forall from: Zahl :: mem_r(w, from, len(w), r2) == mem_r(w, from, len(w), r)' isn't kept by an iteration

### `test/toccata/sieve`

- `sieve` (test/toccata/sieve/sieve.odin 17) — **not proved** — maybe 'invariant forall j in 2..<i :: t[j] ==> is_prime(j)' isn't kept by an iteration

### `test/toccata/space_saving`

- `space_saving` (test/toccata/space_saving/space_saving.odin 65) — **not proved** — maybe 'invariant forall i in 0..<k :: c[i] >= 0' isn't kept by an iteration

### `test/toccata/tortoise_and_hare`

- `first_meeting_index` (test/toccata/tortoise_and_hare/tortoise_and_hare.odin 25) — **not proved** — maybe 'invariant n <= len(next) + 1' isn't kept by an iteration
- `tortoise_and_hare` (test/toccata/tortoise_and_hare/tortoise_and_hare.odin 49) — **not proved** — maybe 'invariant i <= len(next)' isn't kept by an iteration

### `test/toccata/verifythis_2016_tree_traversal`

- `mark_tree` (test/toccata/verifythis_2016_tree_traversal/verifythis_2016_tree_traversal.odin 149) — **not proved** — maybe the return breaks 'ensures all_marked(mark, s)'
- `in_order` (test/toccata/verifythis_2016_tree_traversal/verifythis_2016_tree_traversal.odin 169) — **not proved** — maybe a pointer is nil at its field 'place'

### `test/toccata/verifythis_2017_maximum_sum_submatrix`

- `maximum_submatrix` (test/toccata/verifythis_2017_maximum_sum_submatrix/verifythis_2017_maximum_sum_submatrix.odin 70) — **not proved** — search budget exhausted

### `test/toccata/verifythis_2019_ghc_sort`

- `ghc_sort` (test/toccata/verifythis_2019_ghc_sort/verifythis_2019_ghc_sort.odin 155) — **not proved** — maybe the call of merge_pair breaks its 'requires forall k in 0..<count :: 0 <= start[k] && 0 <= length[k] && length[k] <= len(tmp) - start[k]'

### `test/toccata/verifythis_2021_shearsort`

- `sort_column` (test/toccata/verifythis_2021_shearsort/verifythis_2021_shearsort.odin 137) — **not proved** — search budget exhausted
- `sort_all_columns` (test/toccata/verifythis_2021_shearsort/verifythis_2021_shearsort.odin 202) — **not proved** — search budget exhausted
- `shear_sort` (test/toccata/verifythis_2021_shearsort/verifythis_2021_shearsort.odin 219) — **not proved** — maybe the return breaks 'ensures snake_order(m, n)'

### `test/toccata/verifythis_2021_shearsort_modified`

- `sort_column` (test/toccata/verifythis_2021_shearsort_modified/verifythis_2021_shearsort_modified.odin 141) — **not proved** — search budget exhausted
- `sort_all_columns` (test/toccata/verifythis_2021_shearsort_modified/verifythis_2021_shearsort_modified.odin 214) — **not proved** — search budget exhausted
- `shear_sort` (test/toccata/verifythis_2021_shearsort_modified/verifythis_2021_shearsort_modified.odin 237) — **not proved** — maybe an iteration makes nothing smaller

### `test/toccata/verifythis_fm2012_LRS`

- `sort` (test/toccata/verifythis_fm2012_LRS/verifythis_fm2012_LRS.odin 129) — **not proved** — search budget exhausted
- `create` (test/toccata/verifythis_fm2012_LRS/verifythis_fm2012_LRS.odin 170) — **not proved** — without sort

### `test/toccata/wrap_lines`

- `wrap_lines_plus` (test/toccata/wrap_lines/wrap_lines.odin 94) — **not proved** — search budget exhausted

### `test/wrong`

<details><summary>Deliberately false contracts and their helpers</summary>

- `or_else_value_wrong` (test/wrong/control_flow/control_flow.odin 12) — **wrong** — the return breaks 'ensures result == (x + 1 if x > 0 else 7)'
- `or_return_flag_wrong` (test/wrong/control_flow/control_flow.odin 16) — **wrong** — the return breaks 'ensures result == (x < 0)'
- `or_return_pair_wrong` (test/wrong/control_flow/control_flow.odin 24) — **wrong** — the return breaks 'ensures ok == (x < 0)'
- `or_break_once_wrong` (test/wrong/control_flow/control_flow.odin 31) — **wrong** — the return breaks 'ensures result == (x + 1 if x > 0 else 7)'
- `or_continue_sum_wrong` (test/wrong/control_flow/control_flow.odin 42) — **wrong** — the return breaks 'ensures result == 0'
- `named_flag_wrong` (test/wrong/control_flow/control_flow.odin 53) — **wrong** — the return breaks 'ensures result == (x < 0)'
- `or_return_statement_wrong` (test/wrong/control_flow/control_flow.odin 64) — **wrong** — the return breaks 'ensures result == (x < 0)'
- `or_return_triple_wrong` (test/wrong/control_flow/control_flow.odin 78) — **wrong** — the return breaks 'ensures ok == (x < 0)'
- `stale_named_wrong` (test/wrong/control_flow/control_flow.odin 85) — **wrong** — the return breaks 'ensures !ok ==> value == 0'
- `by_reference_wrong` (test/wrong/control_flow/order.odin 15) — **not verified** — 'bump' changes one of its parameters, so its result needs a name first: value := bump(&x)
- `moved_away_wrong` (test/wrong/control_flow/order.odin 27) — **not verified** — writing to 'a[0]', when the call on the right side may move 'a' to other memory first, isn't supported
- `not_called_wrong` (test/wrong/control_flow/order.odin 34) — **not verified** — 'never_true' changes one of its parameters, so its result needs a name first: value := never_true(&x)
- `enum_else_wrong` (test/wrong/control_flow/status.odin 16) — **wrong** — the return breaks 'ensures result == (x + 1 if x > 0 else 7)'
- `enum_return_wrong` (test/wrong/control_flow/status.odin 20) — **wrong** — the return breaks 'ensures (status == .None) == (x < 0)'
- `union_else_wrong` (test/wrong/control_flow/status.odin 34) — **wrong** — the return breaks 'ensures result == (x + 1 if x > 0 else 7)'
- `union_return_wrong` (test/wrong/control_flow/status.odin 38) — **wrong** — the return breaks 'ensures (status == nil) == (x < 0)'
- `pointer_else_wrong` (test/wrong/control_flow/status.odin 54) — **wrong** — the return breaks 'ensures result == (x + 1 if x > 0 else 7)'
- `pointer_return_wrong` (test/wrong/control_flow/status.odin 59) — **wrong** — the return breaks 'ensures (status == nil) == (x < 0)'
- `ordered_wrong` (test/wrong/control_flow/status.odin 66) — **wrong** — the return breaks 'ensures ok == (x >= 0 || y >= 0)'
- `stale_read_wrong` (test/wrong/control_flow/status.odin 80) — **not verified** — 'mutate' changes one of its parameters, so its result needs a name first: value := mutate(&x)
- `same_wrong` (test/wrong/language/arrays/arrays.odin 9) — **not verified** — calling 'same', which returns a part of what it gets, isn't supported
- `by_result_wrong` (test/wrong/language/arrays/arrays.odin 21) — **not verified** — calling 'same', which returns a part of what it gets, isn't supported
- `gone_wrong` (test/wrong/language/arrays/arrays.odin 29) — **not verified** — calling 'same', which returns a part of what it gets, isn't supported
- `gone_part_wrong` (test/wrong/language/arrays/arrays.odin 35) — **not verified** — calling 'same', which returns a part of what it gets, isn't supported
- `overlap_wrong` (test/wrong/language/arrays/arrays.odin 42) — **not verified** — calling 'take' with slices that may overlap isn't supported
- `overlap_part_wrong` (test/wrong/language/arrays/arrays.odin 48) — **not verified** — calling 'take' with slices that may overlap isn't supported
- `pointer_wrong` (test/wrong/language/arrays/arrays.odin 55) — **not verified** — calling 'set' with 'a' twice, when it changes one of them, isn't supported
- `part_wrong` (test/wrong/language/arrays/arrays.odin 61) — **wrong** — the return breaks 'ensures result == 1'
- `large_wrong` (test/wrong/language/arrays/arrays.odin 69) — **wrong** — the return breaks 'ensures a[0] == 200'
- `field_wrong` (test/wrong/language/arrays/arrays.odin 73) — **not verified** — calling 'take' with slices that may overlap isn't supported
- `not_in_wrong` (test/wrong/language/clauses/short_forms/short_forms.odin 10) — **wrong** — the return breaks 'ensures result not_in 1..<10'
- `without_the_first_wrong` (test/wrong/language/clauses/short_forms/short_forms.odin 14) — **wrong** — the return breaks 'ensures at_least(a, 3)'
- `by_two_wrong` (test/wrong/language/clauses/short_forms/short_forms.odin 18) — **wrong** — the return breaks 'ensures result == add(n)'
- `one_missing_wrong` (test/wrong/language/clauses/short_forms/short_forms.odin 22) — **not verified** — 'at_least' has 'a, n, from', and 1 can't be given to that
- `behind_wrong` (test/wrong/language/defined/defined.odin 9) — **not proved** — 'a[len(a)]' in 'ensures a[len(a)] == a[len(a)]' is only there if 'len(a)' is in 0..<len(a)
- `first_wrong` (test/wrong/language/defined/defined.odin 12) — **not proved** — 'a[0]' in 'ensures a[0] == a[0]' is only there if '0' is in 0..<len(a)
- `in_requires_wrong` (test/wrong/language/defined/defined.odin 15) — **not proved** — 'a[0]' in 'requires a[0] == 42' is only there if '0' is in 0..<len(a)
- `divided_wrong` (test/wrong/language/defined/defined.odin 18) — **not proved** — 'x / y' in 'ensures x / y == x / y' is only there if 'y' isn't 0
- `pointer_wrong` (test/wrong/language/defined/defined.odin 21) — **not proved** — 'p.value' in 'ensures p.value == p.value' is only there if 'p' isn't nil
- `all_wrong` (test/wrong/language/defined/defined.odin 24) — **not proved** — 'a[i]' in 'ensures forall i in 0..=len(a) :: a[i] == a[i]' is only there if 'i' is in 0..<len(a)
- `part_wrong` (test/wrong/language/defined/defined.odin 27) — **not proved** — 'a[1:3]' in 'ensures a[1:3] == a[1:3]' is only there if both ends are in 0..=len(a)
- `index_wrong` (test/wrong/language/defined/defined.odin 30) — **not proved** — 'a[result]' in 'ensures a[result] == a[result]' is only there if 'result' is in 0..<len(a)
- `olds_wrong` (test/wrong/language/defined/defined.odin 33) — **not proved** — 'a[1]' in 'ensures old(a[1]) == old(a[1])' is only there if '1' is in 0..<len(a)
- `no_such_loop_wrong` (test/wrong/language/contracts/code.odin 3) — **not verified** — some of its clauses are broken
- `no_such_label_wrong` (test/wrong/language/contracts/code.odin 9) — **not verified** — some of its clauses are broken
- `two_places_wrong` (test/wrong/language/contracts/code.odin 15) — **not verified** — some of its clauses are broken
- `no_place_wrong` (test/wrong/language/contracts/code.odin 22) — **not verified** — some of its clauses are broken
- `other_code_wrong` (test/wrong/language/contracts/code.odin 25) — **not verified** — its code has changed since its clauses were written, see above
- `false_wrong` (test/wrong/language/contracts/code.odin 27) — **wrong** — the return breaks 'ensures result > x'
- `in_a_comment_wrong` (test/wrong/language/contracts/code.odin 29) — **not verified** — some of its clauses are broken
- `inside_wrong` (test/wrong/language/contracts/code.odin 34) — **not proved** — without same_wrong
- `same_wrong` (test/wrong/language/contracts/code.odin 35) — **not proved** — maybe the return breaks 'ensures result > y'
- `too_late_wrong` (test/wrong/language/defers/defers.odin 4) — **wrong** — the return breaks 'ensures result == 2'
- `only_sometimes_wrong` (test/wrong/language/defers/defers.odin 12) — **wrong** — the return breaks 'ensures n^ == 2'
- `other_order_wrong` (test/wrong/language/defers/defers.odin 19) — **wrong** — the return breaks 'ensures n^ == 2'
- `of_another_type_wrong` (test/wrong/language/generic_inside/generic_inside.odin 9) — **wrong** — the return breaks 'ensures result == max(i64) / 2'
- `of_i8_wrong` (test/wrong/language/generic_inside/generic_inside.odin 12) — **wrong** — the return breaks 'ensures result == 126'
- `with_another_number_wrong` (test/wrong/language/generic_inside/generic_inside.odin 20) — **wrong** — the return breaks 'ensures result == (i if 0 <= i && i < 7 else 0)'
- `sum_wrong` (test/wrong/language/generic/type_parameters.odin 8) — **wrong** — the return breaks 'ensures Zahl(result) == Zahl(x) + Zahl(y)'
- `least_wrong` (test/wrong/language/generic/type_parameters.odin 11) — **wrong** — the return breaks 'ensures result < 0'
- `greatest_wrong` (test/wrong/language/generic/type_parameters.odin 14) — **wrong** — the return breaks 'ensures int(result) >= 255'
- `hundreds_wrong` (test/wrong/language/generic/type_parameters.odin 17) — **wrong** — the return breaks 'ensures Zahl(result) == 200'
- `product_wrong` (test/wrong/language/generic/type_parameters.odin 20) — **wrong** — the return breaks 'ensures Zahl(result) == 300'
- `opposite_wrong` (test/wrong/language/generic/type_parameters.odin 24) — **wrong** — the return breaks 'ensures result <= 0'
- `quotient_wrong` (test/wrong/language/generic/type_parameters.odin 27) — **not proved** — maybe the smallest T is divided by -1
- `converted_wrong` (test/wrong/language/generic/type_parameters.odin 30) — **wrong** — the return breaks 'ensures int(result) == n'
- `narrow_wrong` (test/wrong/language/generic/type_parameters.odin 33) — **not proved** — maybe the return breaks 'ensures Zahl(result) == Zahl(x)'
- `both_wrong` (test/wrong/language/generic/type_parameters.odin 36) — **not proved** — maybe the return breaks 'ensures Zahl(x) * Zahl(y) == Zahl(a) * Zahl(b) ==> x * y == T(a * b)'
- `same_wrong` (test/wrong/language/generic/type_parameters.odin 39) — **not verified** — 'max(S)' is S and 'max(T)' is T, so one of them needs a conversion as in Odin, like S(max(T))
- `least_u8_wrong` (test/wrong/language/generic/type_parameters.odin 44) — **wrong** — the return breaks 'ensures result == -128'
- `two_types_wrong` (test/wrong/language/generic/type_parameters.odin 50) — **not verified** — 'lowest' is polymorphic, and a clause can only use it for the 'T' of its own procedure, not for 'u8'
- `lowest_i64_wrong` (test/wrong/language/generic/type_parameters.odin 53) — **wrong** — the return breaks 'ensures result == 1'
- `appended_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 11) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `popped_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 21) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `by_helper_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 33) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `inner_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 43) — **not verified** — a loop over 'o.inner.items' that changes how long it is, isn't supported
- `local_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 53) — **not verified** — a loop over 't.items' that changes how long it is, isn't supported
- `by_pointer_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 65) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `replaced_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 76) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `emptied_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 86) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `new_name_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 96) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `row_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 107) — **not verified** — a loop over 'rows[0]' that changes how long it is, isn't supported
- `by_reference_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 117) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `deleted_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 127) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `array_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 139) — **not verified** — a loop over 't.rows[0]' that changes how long it is, isn't supported
- `other_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 154) — **not proved** — maybe 'h' could still have the memory that is given back here, if nothing says is_disjoint(g.code.buf, h)
- `down_to_zero_wrong` (test/wrong/language/growing_in_loops/growing_in_loops.odin 166) — **wrong** — the return breaks 'ensures c.pc == old(c.pc) + u32(c.reg)'
- `paint_wrong` (test/wrong/language/heap_nodes/fields/fields.odin 24) — **not proved** — maybe the return breaks 'ensures x.next.color == old(x.next.color)'
- `grow_wrong` (test/wrong/language/heap_nodes/fields/fields.odin 28) — **not proved** — maybe the return breaks 'ensures x.size > old(x.size)'
- `at_wrong` (test/wrong/language/heap_nodes/fields/fields.odin 32) — **not proved** — maybe the return breaks 'ensures y.at == old(y.at)'
- `inner_wrong` (test/wrong/language/heap_nodes/fields/fields.odin 40) — **not proved** — maybe the return breaks 'ensures x.at.x == old(x.at.x)'
- `inner_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 15) — **not proved** — maybe the return breaks 'ensures x.at.x == old(x.at.x)'
- `cells_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 27) — **not proved** — maybe the return breaks 'ensures x.cells[1] == old(x.cells[1])'
- `loop_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 31) — **not proved** — maybe the return breaks 'ensures x.at.x == old(x.at.x)'
- `calls_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 35) — **not proved** — maybe the return breaks 'ensures x.at == old(x.at)'
- `pointer_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 39) — **not verified** — changing 'x' behind a '^V' needs the tag `verif:"heap"` on the pointers in 'V', like in 'next: ^V `verif:"heap"`'
- `number_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 43) — **not verified** — a change of what is behind 'p', which other pointers can see too, isn't supported
- `whole_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 47) — **not verified** — a change of what is behind 'x', which other pointers can see too, isn't supported
- `each_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 51) — **not verified** — changing the elements of something without a name isn't supported
- `slice_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 55) — **not verified** — a slice of something that isn't a variable isn't supported
- `given_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 61) — **not verified** — calling 'set', which changes what is behind '&x.at', needs the tag `verif:"heap"` on the pointers in 'V', like in 'next: ^V `verif:"heap"`'
- `swap_wrong` (test/wrong/language/heap_nodes/inside/inside.odin 65) — **not proved** — maybe the return breaks 'ensures x.at.x == old(x.at.x)'
- `part_wrong` (test/wrong/language/kept_pointers/kept_pointers.odin 15) — **not verified** — a pointer to 't' for 'part', which could keep it, isn't supported
- `count_wrong` (test/wrong/language/kept_pointers/kept_pointers.odin 23) — **not verified** — a pointer to 't' for 'count', which could keep it, isn't supported
- `holder_wrong` (test/wrong/language/kept_pointers/kept_pointers.odin 31) — **not verified** — a pointer to 't' for 'hold', which could keep it, isn't supported
- `total_wrong` (test/wrong/language/maps/maps.odin 5) — **wrong** — the return breaks 'ensures result == sum(m)'
- `part_wrong` (test/wrong/language/maps/maps.odin 14) — **wrong** — the return breaks 'ensures forall k in m :: m[k] <= sum(m)'
- `break_wrong` (test/wrong/language/maps/maps.odin 20) — **wrong** — the return breaks 'ensures result == sum(m)'
- `too_early_wrong` (test/wrong/language/maps/maps.odin 32) — **not proved** — maybe the 'assert k in seen(m)' fails
- `count_wrong` (test/wrong/language/maps/maps.odin 39) — **wrong** — 'invariant n == len(seen(m))' isn't kept by an iteration
- `change_wrong` (test/wrong/language/maps/maps.odin 52) — **not verified** — assigning to a parameter isn't supported
- `twice_wrong` (test/wrong/language/maps/maps.odin 58) — **wrong** — the return breaks 'ensures sum(result) == 5'
- `last_wrong` (test/wrong/language/maps/maps.odin 68) — **wrong** — 'invariant forall k in seen(m) :: m[k] <= last' isn't kept by an iteration
- `last_of_two_wrong` (test/wrong/language/maps/maps.odin 77) — **wrong** — the return breaks 'ensures result == 5'
- `outside_wrong` (test/wrong/language/maps/maps.odin 87) — **not verified** — 'seen(m)' is what a loop over the map 'm' has seen in the rounds before, and there is no such loop around this
- `named_maps_wrong` (test/wrong/language/maps/maps.odin 93) — **wrong** — the return breaks 'ensures result == 8'
- `steps_wrong` (test/wrong/language/lost_lemmas/lost_lemmas.odin 8) — **wrong** — what it says isn't always true
- `written_wrong` (test/wrong/language/lost_lemmas/lost_lemmas.odin 16) — **not proved** — 'invariant total >= 0' isn't kept by an iteration
- `last_wrong` (test/wrong/language/lost_lemmas/lost_lemmas.odin 24) — **not proved** — maybe the return breaks 'ensures result >= 0'
- `first_wrong` (test/wrong/language/lost_lemmas/lost_lemmas.odin 31) — **wrong** — the return breaks 'ensures len(a) == 0 || result >= 0'
- `sum_wrong` (test/wrong/language/lost_lemmas/lost_lemmas.odin 40) — **not proved** — maybe the return breaks 'ensures result >= 0'
- `remove_next_wrong` (test/wrong/language/nodes/nodes.odin 18) — **not proved** — maybe it changes something that isn't in 'modifies node.next'
- `moved_wrong` (test/wrong/language/nodes/nodes.odin 26) — **not proved** — maybe it changes something that isn't in 'modifies node.next.value'
- `alias_wrong` (test/wrong/language/nodes/nodes.odin 33) — **not proved** — maybe it changes something that isn't in 'modifies a.value'
- `caller_wrong` (test/wrong/language/nodes/nodes.odin 37) — **not proved** — maybe the return breaks 'ensures b.next == old(b.next)'
- `forget_other_wrong` (test/wrong/language/nodes/nodes.odin 41) — **not proved** — maybe it changes something that isn't in 'modifies a.children[:]'
- `call_wrong` (test/wrong/language/one_owner/one_owner.odin 13) — **not verified** — in same — returning 's', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `call_2_wrong` (test/wrong/language/one_owner/one_owner.odin 23) — **not verified** — in wrap — a copy of a map (a change of one would be a change of the other too) isn't supported
- `literal_wrong` (test/wrong/language/one_owner/one_owner.odin 31) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `element_wrong` (test/wrong/language/one_owner/one_owner.odin 39) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `field_wrong` (test/wrong/language/one_owner/one_owner.odin 47) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `by_value_wrong` (test/wrong/language/one_owner/one_owner.odin 55) — **not verified** — in change — a copy of a map (a change of one would be a change of the other too) isn't supported
- `loop_wrong` (test/wrong/language/one_owner/one_owner.odin 61) — **not verified** — a loop over something with maps in it that changes a map (each element is a copy, and sees that too) isn't supported
- `loop_2_wrong` (test/wrong/language/one_owner/one_owner.odin 68) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `call_3_wrong` (test/wrong/language/one_owner/one_owner.odin 76) — **not verified** — in same — returning 's', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `call_4_wrong` (test/wrong/language/one_owner/one_owner.odin 84) — **not verified** — in helper — returning 's', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `call_5_wrong` (test/wrong/language/one_owner/one_owner.odin 96) — **not verified** — in behind — returning 's^', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `generic_wrong` (test/wrong/language/one_owner/one_owner.odin 107) — **not verified** — calling 'id' with a T that has a map in it isn't supported
- `generic_map_wrong` (test/wrong/language/one_owner/one_owner.odin 111) — **not verified** — calling 'id' with a T that has a map in it isn't supported
- `clone_wrong` (test/wrong/language/one_owner/one_owner.odin 115) — **not verified** — calling 'slice.clone', which has no clauses in collections/ or in its package, isn't supported
- `copy_wrong` (test/wrong/language/one_owner/one_owner.odin 119) — **not verified** — writing 'b', which may overlap 'a', without 'requires is_disjoint(b, a)' isn't supported
- `loop_element_wrong` (test/wrong/language/one_owner/one_owner.odin 125) — **not verified** — in element — a loop in a procedure without clauses isn't supported
- `two_wrong` (test/wrong/language/one_owner/one_owner.odin 131) — **not verified** — in two — returning 's', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `union_wrong` (test/wrong/language/one_owner/one_owner.odin 139) — **not verified** — in in_union — returning 's', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `either_wrong` (test/wrong/language/one_owner/one_owner.odin 145) — **not verified** — in either — returning 's if c else S{n = s.n}', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `inner_wrong` (test/wrong/language/one_owner/one_owner.odin 149) — **not verified** — in get — returning 'b.s', which has a map that somebody else has too, and only a new one or one of its own variables isn't supported
- `swap_wrong` (test/wrong/language/one_owner/one_owner.odin 155) — **not verified** — 'procedure_155_58' as a value, because it relies on what is being proved, isn't supported
- `append_wrong` (test/wrong/language/one_owner/one_owner.odin 159) — **not verified** — 'm' isn't known here, did you mean 's'?
- `stale_wrong` (test/wrong/language/one_owner/one_owner.odin 163) — **not verified** — a loop over something with maps in it that changes a map (each element is a copy, and sees that too) isn't supported
- `lookup_wrong` (test/wrong/language/one_owner/one_owner.odin 170) — **not verified** — 'in' doesn't work here, '0' is int and 's' is ^map[int]S
- `lookup_2_wrong` (test/wrong/language/one_owner/one_owner.odin 174) — **not verified** — 'in' doesn't work here, '0' is int and 's' is ^map[int]S
- `into_union_wrong` (test/wrong/language/one_owner/one_owner.odin 178) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `switch_wrong` (test/wrong/language/one_owner/one_owner.odin 181) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `block_wrong` (test/wrong/language/one_owner/one_owner.odin 191) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `pointer_wrong` (test/wrong/language/one_owner/one_owner.odin 195) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `changed_wrong` (test/wrong/language/one_owner/one_owner.odin 199) — **not verified** — a copy of a map (a change of one would be a change of the other too) isn't supported
- `asks_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 6) — **wrong** — the return breaks 'ensures result == 2'
- `box_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 13) — **wrong** — the return breaks 'ensures result == 2'
- `too_early_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 20) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `by_default_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 26) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `renamed_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 29) — **wrong** — the return breaks 'ensures result == 2'
- `grows_nothing_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 37) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `always_there_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 43) — **not proved** — maybe the return breaks 'ensures n^ == 2'
- `nobody_asks_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 50) — **not proved** — the call of write breaks its 'requires n != nil'
- `hands_it_on_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 53) — **not proved** — the call of write breaks its 'requires n != nil'
- `reads_it_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 58) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `no_array_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 64) — **not proved** — maybe the return breaks 'ensures result == 2'
- `through_another_name_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 71) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `read_through_it_wrong` (test/wrong/language/nil_pointers/nil_pointers.odin 77) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `swap_wrong` (test/wrong/language/modifies/modifies.odin 12) — **wrong** — it changes something that isn't in 'modifies a[i]'
- `for_a_moment_wrong` (test/wrong/language/modifies/modifies.odin 17) — **not proved** — maybe it changes something that isn't in 'modifies a[0]'
- `moved_wrong` (test/wrong/language/modifies/modifies.odin 27) — **wrong** — it changes something that isn't in 'modifies a[n]'
- `clear_part_wrong` (test/wrong/language/modifies/modifies.odin 42) — **wrong** — it changes something that isn't in 'modifies a[lo:hi]'
- `in_a_part_wrong` (test/wrong/language/modifies/modifies.odin 48) — **wrong** — it changes something that isn't in 'modifies a[lo:hi]'
- `caller_wrong` (test/wrong/language/modifies/modifies.odin 55) — **wrong** — the return breaks 'ensures a[3] == old(a[3])'
- `caller_of_part_wrong` (test/wrong/language/modifies/modifies.odin 59) — **not proved** — maybe it changes something that isn't in 'modifies a[2:6]'
- `gives_more_wrong` (test/wrong/language/modifies/modifies.odin 67) — **not proved** — maybe it changes something that isn't in 'modifies a[2:6]'
- `pay_wrong` (test/wrong/language/modifies/modifies.odin 74) — **wrong** — it changes something that isn't in 'modifies account.balance'
- `put_wrong` (test/wrong/language/modifies/modifies.odin 85) — **not proved** — maybe it changes something that isn't in 'modifies m[key]'
- `put_and_drop_wrong` (test/wrong/language/modifies/modifies.odin 89) — **not proved** — maybe the return breaks 'ensures 5 in m'
- `no_place_wrong` (test/wrong/language/modifies/modifies.odin 92) — **not verified** — 'n' isn't a place that a caller can see: a parameter, and maybe .field, [i] or [from:to] after it
- `no_place_2_wrong` (test/wrong/language/modifies/modifies.odin 95) — **not verified** — 'a[0] + 1' isn't a place that a caller can see: a parameter, and maybe .field, [i] or [from:to] after it
- `smaller_wrong` (test/wrong/language/one_range/one_range.odin 10) — **wrong** — the return breaks 'ensures is_permutation(old(a), a, 2, 4)'
- `in_part_wrong` (test/wrong/language/one_range/one_range.odin 14) — **wrong** — the return breaks 'ensures forall k in 2..<4 :: a[k] > 0'
- `twice_wrong` (test/wrong/language/one_range/one_range.odin 18) — **wrong** — the return breaks 'ensures is_permutation(old(a), a, 2, 5)'
- `false_wrong` (test/wrong/language/one_range/one_range.odin 22) — **wrong** — the return breaks 'ensures false'
- `unknown_wrong` (test/wrong/language/one_range/one_range.odin 30) — **not proved** — maybe the return breaks 'ensures is_permutation(old(a), a, 2, 5)'
- `no_last_call_wrong` (test/wrong/language/one_range/shapes/shapes.odin 12) — **wrong** — the return breaks 'ensures sorted_pairs(a, i, j + 1)'
- `one_too_many_wrong` (test/wrong/language/one_range/shapes/shapes.odin 26) — **wrong** — the return breaks 'ensures forall k in 0..<len(a) :: (k < i || k > j) ==> a[k] == old(a)[k]'
- `not_the_same_wrong` (test/wrong/language/one_range/shapes/shapes.odin 39) — **wrong** — the return breaks 'ensures is_permutation(old(a), a, i, j + 1)'
- `turned_wrong` (test/wrong/language/one_range/shapes/shapes.odin 50) — **wrong** — the return breaks 'ensures sorted_neighbours(a, i, j + 1)'
- `relies_on_it_wrong` (test/wrong/language/one_range/shapes/shapes.odin 77) — **not proved** — maybe the return breaks 'ensures a[0] == old(a)[0]'
- `turned_wrong` (test/wrong/language/other_names/other_names.odin 9) — **wrong** — the return breaks 'ensures result == x'
- `by_math_wrong` (test/wrong/language/other_names/other_names.odin 12) — **wrong** — the return breaks 'ensures result == 7'
- `in_clauses_wrong` (test/wrong/language/other_names/other_names.odin 15) — **wrong** — the return breaks 'ensures result == ones(x) + 1'
- `type_alias_wrong` (test/wrong/language/other_names/other_names.odin 18) — **wrong** — the return breaks 'ensures int(result) == x'
- `second_name_wrong` (test/wrong/language/other_names/other_names.odin 25) — **wrong** — the return breaks 'ensures result == size(a) + 1'
- `plain_wrong` (test/wrong/language/other_packages/other_packages.odin 10) — **wrong** — the return breaks 'ensures is_plain(result)'
- `limit_wrong` (test/wrong/language/other_packages/other_packages.odin 15) — **wrong** — the return breaks 'ensures result <= runes.RUNE_SELF'
- `duration_wrong` (test/wrong/language/other_packages/other_packages.odin 20) — **wrong** — the return breaks 'ensures result < time.Hour'
- `month_wrong` (test/wrong/language/other_packages/other_packages.odin 24) — **wrong** — the return breaks 'ensures result == time.Month.May'
- `unit_wrong` (test/wrong/language/other_packages/other_packages.odin 28) — **wrong** — the return breaks 'ensures result == 1000 * time.Millisecond'
- `step_wrong` (test/wrong/language/never_returning/never_returning.odin 13) — **not proved** — maybe the return breaks 'ensures c.at <= 9'
- `nil_wrong` (test/wrong/language/never_returning/never_returning.odin 20) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `argument_wrong` (test/wrong/language/never_returning/never_returning.odin 27) — **not proved** — maybe an index of 'a' is out of bounds
- `returns_wrong` (test/wrong/language/never_returning/never_returning.odin 35) — **not proved** — maybe the assert fails
- `breaks_requires_wrong` (test/wrong/language/never_returning/never_returning.odin 38) — **not proved** — maybe the call of forever breaks its 'requires x == 3'
- `several_wrong` (test/wrong/language/never_returning/never_returning.odin 49) — **wrong** — the return breaks 'ensures result == 3'
- `which_wrong` (test/wrong/language/never_returning/never_returning.odin 54) — **wrong** — the return breaks 'ensures result == 0x34'
- `mine_wrong` (test/wrong/language/package_variables/another_file.odin 9) — **not proved** — maybe the return breaks 'ensures mine == 2'
- `nil_wrong` (test/wrong/language/package_variables/pointers.odin 18) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `alias_wrong` (test/wrong/language/package_variables/pointers.odin 22) — **not verified** — the package variable 'shared' is a pointer, and 'v', which is changed here, could be behind it
- `alias_2_wrong` (test/wrong/language/package_variables/pointers.odin 26) — **not verified** — the package variable 'shared' is a pointer, and 'v', which is changed here, could be behind it
- `alias_3_wrong` (test/wrong/language/package_variables/pointers.odin 30) — **not verified** — the package variable 'shared' is a pointer, and 'only_one', which is changed here, could be behind it
- `replaced_wrong` (test/wrong/language/package_variables/pointers.odin 34) — **not verified** — the package variable 'shared' is a pointer, and it or what is behind it is changed here
- `by_call_wrong` (test/wrong/language/package_variables/pointers.odin 38) — **not verified** — the package variable 'shared' is a pointer, and it or what is behind it is changed here
- `calls_nil_wrong` (test/wrong/language/package_variables/pointers.odin 43) — **wrong** — the call of read breaks its 'requires shared != nil'
- `address_wrong` (test/wrong/language/package_variables/pointers.odin 47) — **not verified** — the package variable 'shared' is a pointer, and it or what is behind it is changed here
- `up_wrong` (test/wrong/language/package_variables/preds.odin 15) — **wrong** — the return breaks 'ensures both_low(5)'
- `same_wrong` (test/wrong/language/package_variables/preds.odin 19) — **not proved** — maybe the return breaks 'ensures is_low() == old(is_low())'
- `write_wrong` (test/wrong/language/package_variables/preds.odin 23) — **wrong** — the return breaks 'ensures all_low(5)'
- `loop_wrong` (test/wrong/language/package_variables/preds.odin 27) — **wrong** — 'invariant old(is_low())' isn't kept by an iteration
- `two_at_once_wrong` (test/wrong/language/package_variables/preds.odin 34) — **wrong** — the return breaks 'ensures is_low()'
- `itself_wrong` (test/wrong/language/package_variables/preds.odin 42) — **wrong** — the return breaks 'ensures level > 1'
- `two_wrong` (test/wrong/language/package_variables/state.odin 24) — **wrong** — the return breaks 'ensures result == 2 * old(count)'
- `hides_wrong` (test/wrong/language/package_variables/state.odin 28) — **wrong** — the return breaks 'ensures count == old(count)'
- `at_start_wrong` (test/wrong/language/package_variables/state.odin 31) — **wrong** — the return breaks 'ensures count == 0'
- `shadow_wrong` (test/wrong/language/package_variables/state.odin 34) — **wrong** — the return breaks 'ensures g == old(g)'
- `of_written_table_wrong` (test/wrong/language/package_variables/state.odin 41) — **wrong** — the return breaks 'ensures result == 3'
- `by_pointer_wrong` (test/wrong/language/package_variables/state.odin 48) — **wrong** — the return breaks 'ensures g.pc == old(g.pc)'
- `twice_wrong` (test/wrong/language/package_variables/state.odin 56) — **not verified** — calling 'both_change' with 'g' twice, when it changes one of them, isn't supported
- `order_wrong` (test/wrong/language/package_variables/state.odin 60) — **not verified** — 'next' changes one of its parameters, so its result needs a name first: value := next()
- `value_wrong` (test/wrong/language/package_variables/state.odin 66) — **not verified** — 'next' can't be a value, because it uses the package variable 'count', and whoever calls it then doesn't know that
- `variable_wrong` (test/wrong/language/package_variables/state.odin 70) — **not verified** — 'next' can't be a value, because it uses the package variable 'count', and whoever calls it then doesn't know that
- `copy_wrong` (test/wrong/language/package_variables/state.odin 74) — **wrong** — the return breaks 'ensures g.pc == 7'
- `maybe_wrong` (test/wrong/language/package_variables/state.odin 79) — **wrong** — the return breaks 'ensures maybe == nil'
- `push_and_take_wrong` (test/wrong/language/package_variables/state.odin 91) — **wrong** — the return breaks 'ensures result == 6'
- `set_age_wrong` (test/wrong/language/package_variables/state.odin 96) — **wrong** — the return breaks 'ensures ages["b"] == 4'
- `calls_handler_wrong` (test/wrong/language/package_variables/state.odin 101) — **not verified** — the package variable 'handler' is a procedure, and it could be any
- `through_pointer_wrong` (test/wrong/language/package_variables/state.odin 107) — **not verified** — the package variable 'where_is' is a pointer, and it or what is behind it is changed here
- `through_slice_wrong` (test/wrong/language/package_variables/state.odin 113) — **not verified** — the package variable 'view' is a slice, so somebody else can write to it
- `union_in_code_wrong` (test/wrong/language/package_variables/state.odin 120) — **wrong** — the return breaks 'ensures result == 2'
- `map_in_code_wrong` (test/wrong/language/package_variables/state.odin 127) — **wrong** — the return breaks 'ensures result == 1'
- `outside_wrong` (test/wrong/language/package_variables/ways_in.odin 12) — **wrong** — the return breaks 'ensures model.g.pc == old(model.g.pc)'
- `keeps_wrong` (test/wrong/language/package_variables/ways_in.odin 15) — **not proved** — maybe the return breaks 'ensures result == 7'
- `by_group_wrong` (test/wrong/language/package_variables/ways_in.odin 24) — **wrong** — the return breaks 'ensures number == 3'
- `by_default_wrong` (test/wrong/language/package_variables/ways_in.odin 29) — **wrong** — the return breaks 'ensures number == 8'
- `variadic_wrong` (test/wrong/language/package_variables/ways_in.odin 34) — **wrong** — the return breaks 'ensures number == 0'
- `deferred_wrong` (test/wrong/language/package_variables/ways_in.odin 37) — **wrong** — the return breaks 'ensures number == 3'
- `fills_wrong` (test/wrong/language/package_variables/ways_in.odin 42) — **wrong** — the return breaks 'ensures cells[0] == old(cells[0])'
- `part_wrong` (test/wrong/language/package_variables/ways_in.odin 45) — **wrong** — the return breaks 'ensures cells[0] == old(cells[0])'
- `gives_cells_wrong` (test/wrong/language/package_variables/ways_in.odin 52) — **not verified** — calling 'writes_cells' with 'cells' twice, when it changes one of them, isn't supported
- `by_nested_wrong` (test/wrong/language/package_variables/ways_in.odin 61) — **wrong** — the return breaks 'ensures number == old(number)'
- `by_callback_wrong` (test/wrong/language/package_variables/ways_in.odin 66) — **not verified** — 'one_more' can't be a value, because it returns nothing, and whoever calls it then doesn't know that
- `by_table_wrong` (test/wrong/language/package_variables/ways_in.odin 73) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `by_fixed_table_wrong` (test/wrong/language/package_variables/ways_in.odin 78) — **not verified** — 'fixed_callbacks', which isn't a parameter or a local variable, isn't supported
- `too_short_wrong` (test/wrong/language/parts_in_order/parts_in_order.odin 6) — **wrong** — the return breaks 'ensures is_permutation(old(a[i:j]), a[i:j])'
- `index_of_whole_wrong` (test/wrong/language/parts_in_order/parts_in_order.odin 10) — **not proved** — maybe the return breaks 'ensures is_swapped(old(a[i:j + 1]), a[i:j + 1], 0, j)'
- `without_modifies_wrong` (test/wrong/language/parts_in_order/parts_in_order.odin 19) — **not proved** — maybe the return breaks 'ensures is_permutation(old(a), a)'
- `larger_wrong` (test/wrong/language/parts_in_order/parts_in_order.odin 23) — **not proved** — maybe the return breaks 'ensures is_permutation(a[1:6], b[1:6])'
- `smaller_wrong` (test/wrong/language/parts_in_order/parts_in_order.odin 27) — **not proved** — maybe the return breaks 'ensures is_permutation(a[2:5], b[2:5])'
- `moved_wrong` (test/wrong/language/parts_in_order/parts_in_order.odin 32) — **wrong** — the return breaks 'ensures is_permutation(a[1:3], a[0:2])'
- `part_wrong` (test/wrong/language/places/arrays_in_structs.odin 11) — **wrong** — the return breaks 'ensures result == 0'
- `deep_wrong` (test/wrong/language/places/arrays_in_structs.odin 19) — **wrong** — the return breaks 'ensures 1 == 2'
- `pointer_wrong` (test/wrong/language/places/arrays_in_structs.odin 27) — **wrong** — the return breaks 'ensures b.cells[0] == old(b.cells[0])'
- `both_wrong` (test/wrong/language/places/arrays_in_structs.odin 31) — **wrong** — the return breaks 'ensures g.moves[0] == old(g.moves[0])'
- `element_wrong` (test/wrong/language/places/arrays_in_structs.odin 38) — **wrong** — the return breaks 'ensures boards[1].cells[0] == old(boards[1].cells[0])'
- `row_wrong` (test/wrong/language/places/arrays_in_structs.odin 41) — **wrong** — the return breaks 'ensures 1 == 2'
- `given_wrong` (test/wrong/language/places/arrays_in_structs.odin 44) — **wrong** — the return breaks 'ensures result == 1'
- `no_info_wrong` (test/wrong/language/places/arrays_in_structs.odin 57) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `level_wrong` (test/wrong/language/places/arrays_in_structs.odin 61) — **wrong** — the return breaks 'ensures result == e.size'
- `lookup_wrong` (test/wrong/language/places/fields_of_any_type.odin 10) — **wrong** — the return breaks 'ensures result == -1'
- `promoted_wrong` (test/wrong/language/places/kept_fields.odin 31) — **wrong** — the return breaks 'ensures result == 0'
- `call_wrong` (test/wrong/language/places/kept_fields.odin 38) — **wrong** — the return breaks 'ensures result == 7'
- `alias_wrong` (test/wrong/language/places/kept_fields.odin 45) — **wrong** — the return breaks 'ensures result == 8'
- `alias_2_wrong` (test/wrong/language/places/kept_fields.odin 52) — **wrong** — the return breaks 'ensures result == 8'
- `twice_wrong` (test/wrong/language/places/kept_fields.odin 59) — **wrong** — the return breaks 'ensures result == 8'
- `loop_wrong` (test/wrong/language/places/kept_fields.odin 67) — **wrong** — the return breaks 'ensures result == 7'
- `loop_alias_wrong` (test/wrong/language/places/kept_fields.odin 75) — **wrong** — the return breaks 'ensures result == 8'
- `appended_wrong` (test/wrong/language/places/loops_over_fields.odin 10) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `popped_wrong` (test/wrong/language/places/loops_over_fields.odin 20) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `by_helper_wrong` (test/wrong/language/places/loops_over_fields.odin 32) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `inner_wrong` (test/wrong/language/places/loops_over_fields.odin 42) — **not verified** — a loop over 'o.inner.items' that changes how long it is, isn't supported
- `local_wrong` (test/wrong/language/places/loops_over_fields.odin 52) — **not verified** — a loop over 't.items' that changes how long it is, isn't supported
- `by_pointer_wrong` (test/wrong/language/places/loops_over_fields.odin 64) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `replaced_wrong` (test/wrong/language/places/loops_over_fields.odin 75) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `emptied_wrong` (test/wrong/language/places/loops_over_fields.odin 85) — **not verified** — a loop over 's.items' that changes how long it is, isn't supported
- `written_later_wrong` (test/wrong/language/places/loops_over_fields.odin 98) — **wrong** — it stops here, runtime assertion: i != 1 || p.a == 1
- `written_through_a_copy_wrong` (test/wrong/language/places/loops_over_fields.odin 106) — **wrong** — it stops here, runtime assertion: i != 1 || p.a == 1
- `writes_to_the_rest_wrong` (test/wrong/language/places/loops_over_fields.odin 120) — **not verified** — calling 'rest_of', which returns a part of what it gets, isn't supported
- `writes_by_helper_wrong` (test/wrong/language/places/loops_over_fields.odin 129) — **not verified** — in rest_without_clauses — returning 'a[1:]', which somebody else could change, and only a slice made by make, a local one, nil or what a call returns isn't supported
- `writes_by_variable_wrong` (test/wrong/language/places/loops_over_fields.odin 136) — **not verified** — 'rest_of' can't be a value, because it returns a slice, so only its own ensures can say what that is, and whoever calls it then doesn't know that
- `late_alias_wrong` (test/wrong/language/places/places.odin 5) — **not verified** — a loop where 'b' stands for a part of another variable after a round, and didn't before it isn't supported
- `late_part_wrong` (test/wrong/language/places/places.odin 18) — **not verified** — a loop where 'b' stands for a part of another variable after a round, and didn't before it isn't supported
- `late_pointer_wrong` (test/wrong/language/places/places.odin 31) — **not verified** — a loop where 'p' stands for a part of another variable after a round, and didn't before it isn't supported
- `after_branch_wrong` (test/wrong/language/places/places.odin 43) — **wrong** — the return breaks 'ensures result == 0'
- `stale_wrong` (test/wrong/language/places/places.odin 51) — **not verified** — 's', which may point to memory that isn't used any more, isn't supported
- `stale_slice_wrong` (test/wrong/language/places/places.odin 66) — **not verified** — 's', which may point to memory that isn't used any more, isn't supported
- `outer_wrong` (test/wrong/language/places/places.odin 78) — **not verified** — a loop where 'b' stands for a part of another variable after a round, and didn't before it isn't supported
- `map_wrong` (test/wrong/language/places/places.odin 93) — **not verified** — a loop where 'a' may have been deleted after a round, and didn't before it isn't supported
- `swap_wrong` (test/wrong/language/places/places.odin 105) — **wrong** — the return breaks 'ensures result == 0'
- `swap_length_wrong` (test/wrong/language/places/places.odin 114) — **wrong** — the return breaks 'ensures result == 2'
- `take_wrong` (test/wrong/language/places/places.odin 122) — **wrong** — the return breaks 'ensures result == 0'
- `deleted_wrong` (test/wrong/language/places/places.odin 132) — **not verified** — 'a' for something that is declared after it isn't supported
- `used_twice_wrong` (test/wrong/language/places/places.odin 143) — **not verified** — 'b', which may point to memory that isn't used any more, isn't supported
- `step_wrong` (test/wrong/language/pointers_to_pointers/pointers_to_pointers.odin 11) — **not proved** — maybe the return breaks 'ensures p^ != nil'
- `nothing_there_wrong` (test/wrong/language/pointers_to_pointers/pointers_to_pointers.odin 14) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `only_the_first_wrong` (test/wrong/language/pointers_to_pointers/pointers_to_pointers.odin 18) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `behind_both_wrong` (test/wrong/language/pointers_to_pointers/pointers_to_pointers.odin 22) — **not verified** — anything but a plain name here isn't supported
- `keeps_wrong` (test/wrong/language/pointers_to_pointers/pointers_to_pointers.odin 29) — **not verified** — a pointer to 'x' for 'keep', which could keep it, isn't supported
- `a_link_wrong` (test/wrong/language/pointers_to_pointers/pointers_to_pointers.odin 43) — **not verified** — '&n.left' isn't supported
- `swapped_wrong` (test/wrong/language/pointers_to_pointers/pointers_to_pointers.odin 50) — **not proved** — maybe the return breaks 'ensures result == a'
- `next_wrong` (test/wrong/language/printing/printing.odin 5) — **wrong** — the return breaks 'ensures result == a + 1'
- `count_wrong` (test/wrong/language/printing/printing.odin 9) — **wrong** — the return breaks 'ensures result == n'
- `with_number_wrong` (test/wrong/language/procedures/group_defaults/group_defaults.odin 10) — **wrong** — the return breaks 'ensures result == 3 * x + 6'
- `with_pointer_wrong` (test/wrong/language/procedures/group_defaults/group_defaults.odin 15) — **wrong** — the return breaks 'ensures result == x + 3'
- `stale_wrong` (test/wrong/language/procedures/inner_calls/inner_calls.odin 16) — **wrong** — the return breaks 'ensures result == 5 + 5'
- `twice_wrong` (test/wrong/language/procedures/inner_calls/inner_calls.odin 20) — **not verified** — 'next' changes one of its parameters, so its result needs a name first: value := next(p)
- `condition_wrong` (test/wrong/language/procedures/inner_calls/inner_calls.odin 24) — **not verified** — 'next' changes one of its parameters, so its result needs a name first: value := next(p)
- `field_wrong` (test/wrong/language/procedures/inner_calls/inner_calls.odin 28) — **not verified** — 'next' changes one of its parameters, so its result needs a name first: value := next(p)
- `other_way_wrong` (test/wrong/language/procedures/procedures.odin 14) — **wrong** — the return breaks 'ensures result == (x < y)'
- `chosen_wrong` (test/wrong/language/procedures/procedures.odin 20) — **wrong** — the return breaks 'ensures result == (x < y)'
- `maybe_nil_wrong` (test/wrong/language/procedures/procedures.odin 28) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `nil_wrong` (test/wrong/language/procedures/procedures.odin 31) — **not proved** — maybe 'order.less' is nil when it is called
- `nil_argument_wrong` (test/wrong/language/procedures/procedures.odin 40) — **wrong** — it stops in the statement that begins here, a pointer is nil
- `another_one_wrong` (test/wrong/language/procedures/procedures.odin 45) — **wrong** — the return breaks 'ensures result == b.less(x, y)'
- `turned_wrong` (test/wrong/language/procedures/procedures.odin 49) — **wrong** — the return breaks 'ensures result == order.less(y, x)'
- `in_an_array_wrong` (test/wrong/language/procedures/procedures.odin 52) — **wrong** — the return breaks 'ensures result > 0'
- `unchanged_wrong` (test/wrong/language/procedures/procedures.odin 72) — **wrong** — the return breaks 'ensures result == 3'
- `requires_wrong` (test/wrong/language/procedures/procedures.odin 80) — **not proved** — the call of add_to breaks its 'requires c.count < 1000'
- `one_of_two_wrong` (test/wrong/language/procedures/procedures.odin 87) — **wrong** — the return breaks 'ensures result == 12'
- `in_a_loop_wrong` (test/wrong/language/procedures/procedures.odin 96) — **wrong** — the return breaks 'ensures result == 100 + 3 * n'
- `unknown_wrong` (test/wrong/language/procedures/procedures.odin 108) — **not verified** — calling 'c->step', which gets a pointer and could be any procedure, isn't supported
- `about_itself_wrong` (test/wrong/language/procedures/procedures.odin 112) — **not verified** — its clauses use a pred that is about 'about_itself_wrong' itself
- `nil_parameter_wrong` (test/wrong/language/procedures/unknown.odin 28) — **wrong** — the return breaks 'ensures !result'
- `nil_copy_wrong` (test/wrong/language/procedures/unknown.odin 31) — **wrong** — the return breaks 'ensures !result'
- `nil_by_helper_wrong` (test/wrong/language/procedures/unknown.odin 39) — **wrong** — the return breaks 'ensures !result'
- `nil_passed_on_wrong` (test/wrong/language/procedures/unknown.odin 45) — **wrong** — the return breaks 'ensures !result'
- `nil_in_struct_wrong` (test/wrong/language/procedures/unknown.odin 48) — **wrong** — the return breaks 'ensures !result'
- `nil_in_array_wrong` (test/wrong/language/procedures/unknown.odin 54) — **wrong** — the return breaks 'ensures !result'
- `nil_chosen_wrong` (test/wrong/language/procedures/unknown.odin 60) — **wrong** — the return breaks 'ensures !result'
- `nil_default_wrong` (test/wrong/language/procedures/unknown.odin 66) — **wrong** — the return breaks 'ensures !result'
- `nil_early_wrong` (test/wrong/language/procedures/unknown.odin 73) — **wrong** — the return breaks 'ensures result == 1'
- `twice_wrong` (test/wrong/language/procedures/unknown.odin 84) — **wrong** — the return breaks 'ensures result'
- `twice_of_field_wrong` (test/wrong/language/procedures/unknown.odin 88) — **wrong** — the return breaks 'ensures result'
- `twice_of_element_wrong` (test/wrong/language/procedures/unknown.odin 95) — **wrong** — the return breaks 'ensures result'
- `twice_by_another_wrong` (test/wrong/language/procedures/unknown.odin 106) — **wrong** — the return breaks 'ensures result'
- `passed_to_twice_wrong` (test/wrong/language/procedures/unknown.odin 121) — **not proved** — the call of twice breaks its 'requires is_pure(f)'
- `pure_if_positive_wrong` (test/wrong/language/procedures/unknown.odin 126) — **wrong** — the return breaks 'ensures result'
- `says_it_wrong` (test/wrong/language/procedures/unknown.odin 133) — **wrong** — the return breaks 'ensures is_pure(f)'
- `asserted_wrong` (test/wrong/language/procedures/unknown.odin 138) — **not proved** — maybe the 'assert first == f(x)' fails
- `in_invariant_wrong` (test/wrong/language/procedures/unknown.odin 146) — **not proved** — maybe 'invariant first == f(1)' doesn't hold before the loop
- `writes_wrong` (test/wrong/language/procedures/unknown.odin 157) — **wrong** — the return breaks 'ensures result == 2'
- `writes_twice_wrong` (test/wrong/language/procedures/unknown.odin 165) — **wrong** — the return breaks 'ensures result'
- `member_wrong` (test/wrong/language/procedures/unknown.odin 174) — **wrong** — the return breaks 'ensures result == 2'
- `boxed_wrong` (test/wrong/language/procedures/unknown.odin 182) — **wrong** — the return breaks 'ensures result == 2'
- `of_caller_wrong` (test/wrong/language/procedures/unknown.odin 190) — **wrong** — the return breaks 'ensures result == old(a[0])'
- `maybe_read_wrong` (test/wrong/language/procedures/unknown.odin 197) — **wrong** — the return breaks 'ensures result == 2'
- `stored_wrong` (test/wrong/language/procedures/unknown.odin 206) — **wrong** — the return breaks 'ensures result == 2'
- `by_pred_wrong` (test/wrong/language/procedures/unknown.odin 219) — **wrong** — the return breaks 'ensures result == 2'
- `passed_to_once_wrong` (test/wrong/language/procedures/unknown.odin 230) — **not proved** — maybe the clauses of 'once' need a procedure that changes nothing
- `in_literal_wrong` (test/wrong/language/procedures/unknown.odin 246) — **not proved** — maybe the call of with_zero breaks its 'requires is_zero_for_nothing(o)'
- `make_op_wrong` (test/wrong/language/procedures/unknown.odin 251) — **not proved** — maybe the clauses call a procedure in what is returned, so it has to be one that changes nothing
- `bump_wrong` (test/wrong/language/procedures/unknown.odin 275) — **not verified** — 'bump' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `field_wrong` (test/wrong/language/procedures/unknown.odin 282) — **not verified** — 'bump' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `change_wrong` (test/wrong/language/procedures/unknown.odin 285) — **not verified** — 'change' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `by_copy_wrong` (test/wrong/language/procedures/unknown.odin 292) — **not verified** — 'by_copy' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `by_copied_box_wrong` (test/wrong/language/procedures/unknown.odin 299) — **not verified** — 'by_copied_box' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `by_call_wrong` (test/wrong/language/procedures/unknown.odin 306) — **not verified** — 'by_call' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `by_loop_wrong` (test/wrong/language/procedures/unknown.odin 313) — **not verified** — 'by_loop' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `literal_wrong` (test/wrong/language/procedures/unknown.odin 320) — **not verified** — the procedure on line 322 can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `any_wrong` (test/wrong/language/procedures/unknown.odin 339) — **wrong** — the return breaks 'ensures result == old(a[0])'
- `any_step_wrong` (test/wrong/language/procedures/unknown.odin 346) — **wrong** — the return breaks 'ensures result == old(a[0])'
- `any_bump_wrong` (test/wrong/language/procedures/unknown.odin 353) — **not verified** — 'bump' can't be a value, because it changes one of its parameters, and whoever calls it then doesn't know that
- `up_to_wrong` (test/wrong/language/sized_loops/sized_loops.odin 7) — **wrong** — the return breaks 'ensures result == int(n)'
- `bytes_wrong` (test/wrong/language/sized_loops/sized_loops.odin 14) — **wrong** — the return breaks 'ensures false'
- `indexed_wrong` (test/wrong/language/sized_loops/sized_loops.odin 17) — **wrong** — it stops here, Bounds check failed: 7 is out of range 0..<7
- `turned_wrong` (test/wrong/language/sized_loops/sized_loops.odin 22) — **wrong** — the return breaks 'ensures result == 0'
- `shifted_wrong` (test/wrong/language/sized_loops/sized_loops.odin 28) — **wrong** — it stops here, runtime assertion: result == 0
- `twice_wrong` (test/wrong/language/sized_loops/sized_loops.odin 35) — **wrong** — the return breaks 'ensures result'
- `counts_wrong` (test/wrong/language/sized_loops/sized_loops.odin 41) — **wrong** — the return breaks 'ensures result == n'
- `down_u_wrong` (test/wrong/language/sized_loops/sized_loops.odin 45) — **wrong** — the return breaks 'ensures result == n'
- `low_wrong` (test/wrong/language/sized_loops/sized_loops.odin 48) — **wrong** — the return breaks 'ensures result'
- `shifted_up_wrong` (test/wrong/language/sized_loops/sized_loops.odin 52) — **wrong** — the return breaks 'ensures result <= 4'
- `range_wrong` (test/wrong/language/sized_loops/sized_loops.odin 55) — **wrong** — the return breaks 'ensures false'
- `bytes_by_hand_wrong` (test/wrong/language/sized_loops/sized_loops.odin 58) — **wrong** — the return breaks 'ensures false'
- `bytes_3_wrong` (test/wrong/language/sized_loops/sized_loops.odin 61) — **wrong** — the return breaks 'ensures false'
- `first_wrong` (test/wrong/language/tables/tables.odin 12) — **wrong** — the return breaks 'ensures b <= 0x80 ==> result == 1'
- `last_wrong` (test/wrong/language/tables/tables.odin 15) — **wrong** — the return breaks 'ensures b > 0xf3 ==> result == 0'
- `gap_wrong` (test/wrong/language/tables/tables.odin 18) — **wrong** — the return breaks 'ensures b < 0xc2 ==> result == 1'
- `empty_wrong` (test/wrong/language/tables/tables.odin 22) — **wrong** — the return breaks 'ensures result > 0'
- `outside_wrong` (test/wrong/language/tables/tables.odin 26) — **wrong** — it stops here, Bounds check failed: 10 is out of range 0..<10
- `written_wrong` (test/wrong/language/tables/tables.odin 30) — **wrong** — the return breaks 'ensures result == (0 if i < 3 else 4)'
- `in_forall_wrong` (test/wrong/language/tables/tables.odin 37) — **wrong** — the return breaks 'ensures forall k in 0..<10 :: limits[k].low >= 0'
- `two_sizes_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 26) — **not verified** — 'a' is i32 and 'b' is int, so both need a conversion, like int(a) and int(b)
- `two_signs_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 29) — **not verified** — 'a' is u8 and 'b' is i8, so both need a conversion, like int(a) and int(b)
- `two_floats_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 32) — **not verified** — 'a' is f32 and 'b' is f64, so one of them needs a conversion as in Odin, like f64(a)
- `int_and_float_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 35) — **not verified** — 'a' is int and 'b' is f64, so one of them needs a conversion as in Odin, like f64(a)
- `fraction_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 38) — **not verified** — 'a' is int and '1.5' is Real, and Odin doesn't make an integer of a fraction
- `int_and_bool_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 41) — **not verified** — '==' doesn't work here, 'a' is int and 'true' is bool
- `enum_and_int_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 44) — **not verified** — '==' doesn't work here, 'c' is Color and '0' is int
- `and_of_int_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 47) — **not verified** — '&&' doesn't work here, 'a' is int and 'true' is bool
- `argument_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 50) — **not verified** — parameter 1 of 'is_small' has to be 'x: int', but 'a' is 'i32'
- `count_of_arguments_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 53) — **not verified** — 'is_small' has 'x', and 2 can't be given to that
- `one_t_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 56) — **not verified** — parameter 2 of 'same' has to be 'b: $T' and T is int, but 'b' is 'bool'
- `element_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 60) — **not verified** — parameter 2 of 'all_are' has to be 'x: T' and T is int, but 'true' is 'bool'
- `constant_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 64) — **not verified** — 'N' of 'below' has to be a constant
- `where_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 67) — **not verified** — 'twice' isn't for these types: intrinsics.type_is_integer(T)
- `too_long_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 70) — **not verified** — 'is_short' isn't for these types: N <= 4
- `no_member_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 73) — **not verified** — there is a 'size', but not for these types
- `other_member_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 76) — **wrong** — the return breaks 'ensures size(a) == 1'
- `no_lemma_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 79) — **not verified** — there is no lemma in 'about_size' for these types
- `quantified_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 83) — **not verified** — '+' doesn't work here, 'x' is bool and '1' is int
- `too_large_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 90) — **wrong** — the return breaks 'ensures int(double(x)) == 400'
- `doubled_wrong` (test/wrong/language/typed_definitions/typed_definitions.odin 93) — **wrong** — the return breaks 'ensures int(result) == int(x) + int(x)'
- `is_bad_wrong` (test/wrong/language/types/nil_of_enums.odin 8) — **wrong** — the return breaks 'ensures result == (e == .Bad)'
- `without_zero_wrong` (test/wrong/language/types/nil_of_enums.odin 11) — **not verified** — '==' on these types isn't supported
- `c_nil_and_empty_wrong` (test/wrong/language/types/types.odin 4) — **wrong** — the return breaks 'ensures result'
- `c_lengths_wrong` (test/wrong/language/types/types.odin 7) — **wrong** — the return breaks 'ensures len(x) == len(y) ==> x == y'
- `c_zero_wrong` (test/wrong/language/types/types.odin 10) — **not verified** — '"a\x00b"' as a 'cstring', when it is a 'string', isn't supported
- `c_nil_wrong` (test/wrong/language/types/types.odin 13) — **wrong** — the return breaks 'ensures x != nil'
- `c_text_wrong` (test/wrong/language/types/types.odin 16) — **wrong** — the return breaks 'ensures result == "ab"'
- `ints_wrong` (test/wrong/language/types/types.odin 19) — **wrong** — the return breaks 'ensures #Real(result == x)'
- `narrow_wrong` (test/wrong/language/types/types.odin 22) — **wrong** — the return breaks 'ensures #Real(result == x)'
- `next_wrong` (test/wrong/language/types/types.odin 25) — **wrong** — the return breaks 'ensures result > x'
- `too_large_wrong` (test/wrong/language/types/types.odin 28) — **wrong** — the return breaks 'ensures fp_is_finite(result)'
- `close_wrong` (test/wrong/language/types/types.odin 32) — **wrong** — the return breaks 'ensures #Real(abs(result - (x + y)) <= 0.0001)'
- `tenth_wrong` (test/wrong/language/types/types.odin 35) — **wrong** — the return breaks 'ensures #Real(result == 0.1)'
- `order_wrong` (test/wrong/language/types/types.odin 40) — **wrong** — the return breaks 'ensures result == 2'
- `turned_wrong` (test/wrong/language/types/types.odin 43) — **wrong** — the return breaks 'ensures result == m[1, 0]'
- `outside_wrong` (test/wrong/language/types/types.odin 47) — **wrong** — it stops here, Invalid matrix indices: [2, 0] is out of range [0..<2, 0..<3]
- `outside_row_wrong` (test/wrong/language/types/types.odin 51) — **wrong** — it stops here, Invalid matrix indices: [2, 2] is out of range [0..<2, 0..<3]
- `product_wrong` (test/wrong/language/types/types.odin 54) — **wrong** — the return breaks 'ensures result == b * a'
- `float_product_wrong` (test/wrong/language/types/types.odin 57) — **not verified** — '*' on these types isn't supported
- `conjugated_wrong` (test/wrong/language/types/types.odin 60) — **wrong** — the return breaks 'ensures result == z'
- `complex_product_wrong` (test/wrong/language/types/types.odin 63) — **wrong** — the return breaks 'ensures real(result) == real(a) * real(b)'
- `literal_wrong` (test/wrong/language/types/types.odin 66) — **wrong** — the return breaks 'ensures real(result) == 1'
- `is_ab_wrong` (test/wrong/language/types/types.odin 70) — **not proved** — maybe the return breaks 'ensures result == (s == "AB")'
- `mixed_with_text_wrong` (test/wrong/language/types/types.odin 74) — **wrong** — the return breaks 'ensures result == x ~ 66'
- `both_wrong` (test/wrong/language/witnesses/witnesses.odin 46) — **not verified** — 'x' could be u8 or Zahl here, so it needs its type: 'x: u8'
- `caller_wrong` (test/wrong/language/witnesses/witnesses.odin 18) — **wrong** — the return breaks 'ensures result >= 0'
- `other_wrong` (test/wrong/language/witnesses/witnesses.odin 23) — **wrong** — the return breaks 'ensures result <= n'
- `changes_it_wrong` (test/wrong/language/witnesses/witnesses.odin 26) — **not verified** — 'n' is a witness, so it stays what it is. 'ghost n: ...' is for what changes
- `labels_wrong` (test/wrong/language/witnesses/witnesses.odin 32) — **not verified** — 'old(a[0])' is u8 and 'len(a)' is int, so one of them needs a conversion as in Odin, like int(old(a[0]))
- `next_wrong` (test/wrong/language/witnesses/witnesses.odin 55) — **wrong** — the return breaks 'ensures result < high'
- `falls_through_wrong` (test/wrong/overview/overview.odin 7) — **wrong** — the return breaks 'ensures result == 1'
- `order_of_defers_wrong` (test/wrong/overview/overview.odin 16) — **wrong** — the return breaks 'ensures result == 21'
- `result_that_starts_as_something_wrong` (test/wrong/overview/overview.odin 19) — **wrong** — the return breaks 'ensures n == 0'
- `reversed_wrong` (test/wrong/overview/overview.odin 22) — **wrong** — the return breaks 'ensures result == 12'
- `out_of_a_block_wrong` (test/wrong/overview/overview.odin 25) — **wrong** — the return breaks 'ensures result == 1'
- `bits_of_nan_wrong` (test/wrong/overview/overview.odin 30) — **not proved** — maybe the return breaks 'ensures result'
- `through_a_float_wrong` (test/wrong/overview/overview.odin 33) — **not proved** — maybe the return breaks 'ensures result == x'
- `order_after_remove_wrong` (test/wrong/overview/overview.odin 37) — **wrong** — the return breaks 'ensures forall k in 0..<len(a) :: a[k] == old(a)[k]'
- `longer_wrong` (test/wrong/overview/overview.odin 40) — **wrong** — the return breaks 'ensures len(a) == n'
- `capacity_wrong` (test/wrong/overview/overview.odin 43) — **wrong** — the return breaks 'ensures result == len(a)'
- `sorted_wrong` (test/wrong/overview/overview.odin 47) — **wrong** — the return breaks 'ensures a[0] == old(a)[0]'
- `variadic_wrong` (test/wrong/overview/overview.odin 50) — **wrong** — the return breaks 'ensures result == 3'
- `print_wrong` (test/wrong/overview/overview.odin 55) — **wrong** — it stops here, Bounds check failed: 3 is out of range 0..<1
- `build_wrong` (test/wrong/overview/overview.odin 59) — **not proved** — maybe the return breaks 'ensures result == 2'
- `nil_procedure_wrong` (test/wrong/overview/overview.odin 62) — **not proved** — maybe 'g' is nil when it is called
- `unwritten_wrong` (test/wrong/overview/overview.odin 65) — **wrong** — the return breaks 'ensures result == 0'
- `other_branch_wrong` (test/wrong/overview/overview.odin 72) — **wrong** — the return breaks 'ensures result == 1'
- `smaller_wrong` (test/wrong/own_names/own_names.odin 18) — **wrong** — the return breaks 'ensures result <= b'
- `first_wrong` (test/wrong/own_names/own_names.odin 21) — **wrong** — the return breaks 'ensures result == a[0]'
- `length_wrong` (test/wrong/own_names/own_names.odin 24) — **wrong** — the return breaks 'ensures result > 0'
- `own_delete_wrong` (test/wrong/own_names/own_names.odin 32) — **not verified** — in delete — a loop in a procedure without clauses isn't supported
- `own_assert_wrong` (test/wrong/own_names/own_names.odin 38) — **wrong** — the return breaks 'ensures a[0] == 5'
- `pointer_wrong` (test/wrong/places/places.odin 10) — **wrong** — the return breaks 'ensures result == 1'
- `second_pointer_wrong` (test/wrong/places/places.odin 13) — **wrong** — the return breaks 'ensures result == 1'
- `pointer_to_a_field_wrong` (test/wrong/places/places.odin 16) — **wrong** — the return breaks 'ensures result == 1'
- `pointer_to_an_element_wrong` (test/wrong/places/places.odin 20) — **wrong** — the return breaks 'ensures result == 0'
- `one_of_two_wrong` (test/wrong/places/places.odin 23) — **wrong** — the return breaks 'ensures result == 1'
- `new_in_a_loop_wrong` (test/wrong/places/places.odin 28) — **wrong** — the return breaks 'ensures result == 0'
- `shadow_in_a_loop_wrong` (test/wrong/places/places.odin 32) — **wrong** — the return breaks 'ensures result == 3'
- `part_in_a_loop_wrong` (test/wrong/places/places.odin 45) — **wrong** — the return breaks 'ensures result == 0'
- `part_wrong` (test/wrong/places/places.odin 48) — **wrong** — the return breaks 'ensures result == 2'
- `reference_wrong` (test/wrong/places/places.odin 51) — **wrong** — the return breaks 'ensures result == 1'
- `call_wrong` (test/wrong/places/places.odin 57) — **wrong** — the return breaks 'ensures result == 1'
- `far_away_wrong` (test/wrong/places/places.odin 69) — **wrong** — the return breaks 'ensures result == 1'
- `using_wrong` (test/wrong/places/places.odin 74) — **wrong** — the return breaks 'ensures result == 1'
- `using_in_a_loop_wrong` (test/wrong/places/places.odin 78) — **wrong** — the return breaks 'ensures result == 0'
- `longer_in_a_loop_wrong` (test/wrong/places/places.odin 82) — **not verified** — a loop over 'a' that changes how long it is, isn't supported
- `defer_wrong` (test/wrong/places/places.odin 94) — **wrong** — the return breaks 'ensures result == 5'
- `defer_in_a_block_wrong` (test/wrong/places/places.odin 97) — **wrong** — the return breaks 'ensures result == 1'
- `same_key_wrong` (test/wrong/places/places.odin 100) — **wrong** — the return breaks 'ensures result == 2'
- `keys_of_a_loop_wrong` (test/wrong/places/places.odin 103) — **wrong** — the return breaks 'ensures result == 1'
- `cleared_wrong` (test/wrong/places/places.odin 107) — **not proved** — maybe the return breaks 'ensures result'
- `empty_is_nil_wrong` (test/wrong/places/places.odin 111) — **wrong** — the return breaks 'ensures result'
- `one_wrong` (test/wrong/when/one.odin 8) — **not proved** — maybe the return breaks 'ensures result == 20 + SHARED'
- `two_wrong` (test/wrong/when/two.odin 12) — **not proved** — maybe the return breaks 'ensures result == 10 + LAST'
- `shadow_wrong` (test/wrong/word_operations/words.odin 8) — **wrong** — the return breaks 'ensures result == 3'
- `global_wrong` (test/wrong/word_operations/words.odin 11) — **wrong** — the return breaks 'ensures result == 2'
- `negative_overflow_wrong` (test/wrong/word_operations/words.odin 15) — **wrong** — the return breaks 'ensures !result'
- `subtract_min_wrong` (test/wrong/word_operations/words.odin 22) — **wrong** — the return breaks 'ensures !result'
- `narrow_wrong` (test/wrong/word_operations/words.odin 29) — **wrong** — the return breaks 'ensures result == 0'
- `carry_wrong` (test/wrong/word_operations/words.odin 33) — **wrong** — the return breaks 'ensures !result'
- `unsigned_wrap_wrong` (test/wrong/word_operations/words.odin 40) — **wrong** — the return breaks 'ensures result > x'
- `mask_wrong` (test/wrong/word_operations/words.odin 44) — **wrong** — the return breaks 'ensures result == 0'
- `cast_shift_wrong` (test/wrong/word_operations/words.odin 49) — **wrong** — the return breaks 'ensures result == 0'
- `returned_shift_wrong` (test/wrong/word_operations/words.odin 52) — **wrong** — the return breaks 'ensures result == 0'
- `cast_mask_wrong` (test/wrong/word_operations/words.odin 55) — **wrong** — the return breaks 'ensures result == 0'
- `unequal_shifts_wrong` (test/wrong/word_operations/words.odin 57) — **wrong** — the return breaks 'ensures result == (x >> k) & mask'
- `signed_shift_wrong` (test/wrong/word_operations/words.odin 60) — **wrong** — the return breaks 'ensures result == (x >> k) & mask'
- `other_divisor_wrong` (test/wrong/word_operations/words.odin 64) — **wrong** — the return breaks 'ensures result < z'
- `product_high_wrong` (test/wrong/word_operations/words.odin 67) — **wrong** — the return breaks 'ensures result < 254'
- `signed_middle_wrong` (test/wrong/word_operations/words.odin 71) — **wrong** — the return breaks 'ensures result == u128(x)'
- `signed_product_overflows_wrong` (test/wrong/word_operations/words.odin 74) — **wrong** — the return breaks 'ensures result == (i16(x) * i16(y) <= -128 || i16(x) * i16(y) > 127)'
- `unsigned_product_overflows_wrong` (test/wrong/word_operations/words.odin 80) — **wrong** — the return breaks 'ensures result == (u16(x) * u16(y) >= 255)'
- `up_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 5) — **wrong** — what it says isn't always true
- `down_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 10) — **wrong** — what it says isn't always true
- `before_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 15) — **wrong** — what it says isn't always true
- `inclusive_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 20) — **wrong** — what it says isn't always true
- `unequal_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 25) — **wrong** — what it says isn't always true
- `not_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 30) — **wrong** — what it says isn't always true
- `even_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 35) — **wrong** — what it says isn't always true
- `one_less_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 44) — **wrong** — what it says isn't always true
- `opposite_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 49) — **wrong** — what it says isn't always true
- `some_two_wrong` (test/wrong/language/clauses/neighbours/neighbours.1prover 54) — **wrong** — what it says isn't always true
- `shadow_wrong` (test/wrong/language/names/names.1prover 5) — **wrong** — what it says isn't always true
- `capture_wrong` (test/wrong/language/names/names.1prover 7) — **wrong** — what it says isn't always true
- `exists_wrong` (test/wrong/language/names/names.1prover 9) — **wrong** — what it says isn't always true
- `element_wrong` (test/wrong/language/names/names.1prover 11) — **wrong** — what it says isn't always true
- `element_capture_wrong` (test/wrong/language/names/names.1prover 13) — **wrong** — what it says isn't always true
- `range_wrong` (test/wrong/language/names/names.1prover 16) — **wrong** — what it says isn't always true
- `earlier_range_wrong` (test/wrong/language/names/names.1prover 18) — **wrong** — what it says isn't always true
- `hint_wrong` (test/wrong/language/names/names.1prover 20) — **wrong** — what it says isn't always true
- `less_wrong` (test/wrong/language/names/names.1prover 23) — **wrong** — what it says isn't always true
- `never_wrong` (test/wrong/language/sidecars/code.1prover 7) — **wrong** — what it says isn't always true
- `always_wrong` (test/wrong/language/sidecars/code.1prover 8) — **wrong** — what it says isn't always true
- `up_wrong` (test/wrong/language/clauses/counting_preds/counting_preds.1prover 10) — **wrong** — what it says isn't always true
- `up_2_wrong` (test/wrong/language/clauses/counting_preds/counting_preds.1prover 15) — **wrong** — what it says isn't always true
- `up_3_wrong` (test/wrong/language/clauses/counting_preds/counting_preds.1prover 20) — **wrong** — what it says isn't always true
- `down_wrong` (test/wrong/language/clauses/counting_preds/counting_preds.1prover 25) — **wrong** — what it says isn't always true
- `pos_wrong` (test/wrong/language/clauses/counting_preds/counting_preds.1prover 30) — **wrong** — what it says isn't always true
- `pos_2_wrong` (test/wrong/language/clauses/counting_preds/counting_preds.1prover 35) — **wrong** — what it says isn't always true
- `nothing_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 14) — **not proved** — maybe the return breaks 'ensures false'
- `same_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 17) — **not proved** — maybe the return breaks 'ensures result'
- `link_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 21) — **not proved** — maybe the return breaks 'ensures x.left == old(x.left)'
- `calls_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 31) — **not proved** — maybe the return breaks 'ensures y.left == old(y.left)'
- `twice_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 35) — **not proved** — maybe the return breaks 'ensures false'
- `too_much_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 39) — **not proved** — maybe it changes something that isn't in 'modifies x.left'
- `list_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 43) — **not proved** — maybe the return breaks 'ensures false'
- `loop_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 47) — **not proved** — maybe the return breaks 'ensures x.key == old(x.key)'
- `freed_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 55) — **not verified** — 'free(a)' of something that isn't a local variable with memory of its own isn't supported
- `freed2_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 58) — **not verified** — 'free(a)', because something else could still point there, isn't supported
- `mixed_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 61) — **not verified** — the type 'Node' isn't supported
- `join_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 65) — **not proved** — maybe the return breaks 'ensures is_tree(result)'
- `back_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 69) — **not proved** — maybe the return breaks 'ensures is_tree(l)'
- `back2_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 73) — **not proved** — maybe the return breaks 'ensures is_tree(l)'
- `chain_wrong` (test/wrong/language/heap_nodes/new_nodes/new_nodes.odin 77) — **not proved** — maybe the return breaks 'ensures is_tree(result)'
- `rename_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 29) — **not proved** — maybe the return breaks 'ensures a.name == old(a.name)'
- `shared_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 37) — **not proved** — maybe the return breaks 'ensures a.first.value == old(a.first.value)'
- `add_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 41) — **not proved** — maybe the return breaks 'ensures list(o.first)'
- `through_the_owner_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 46) — **not proved** — maybe the return breaks 'ensures owned(x)'
- `two_kinds_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 50) — **not verified** — which nodes 'owned' looks at isn't known, because 'x.owner.name' isn't a field of the same kind of node
- `unasked_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 54) — **not verified** — which nodes 'unasked' looks at isn't known, because 'x.next' could be nil where a field of it is read, so it has to be after 'x.next != nil &&' or 'x.next == nil ||'
- `nothing_to_visit_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 57) — **not verified** — visits() needs a recursive pred over nodes and a node, like visits(list(x), n)
- `without_a_tag_wrong` (test/wrong/language/heap_nodes/two_kinds/two_kinds.odin 62) — **not verified** — a clause can't use 'Loose', because the type of its field 'plain' can't be in a struct: in a struct with the tag `verif:"heap"` a pointer can only lead to a struct with this tag, and 'Plain' has none
- `link_wrong` (test/wrong/language/heap_nodes/trees/trees.odin 24) — **not proved** — maybe the return breaks 'ensures is_tree(x)'
- `circle_wrong` (test/wrong/language/heap_nodes/trees/trees.odin 28) — **not proved** — maybe the return breaks 'ensures is_tree(x.left)'
- `nothing_wrong` (test/wrong/language/heap_nodes/trees/trees.odin 32) — **not proved** — maybe the return breaks 'ensures false'
- `any_wrong` (test/wrong/language/heap_nodes/trees/trees.odin 36) — **not proved** — maybe the return breaks 'ensures is_tree(x)'
- `has_zero_wrong` (test/wrong/language/maps/keys_in_preds/keys_in_preds.1prover 3) — **wrong** — what it says isn't always true
- `one_more_wrong` (test/wrong/language/maps/keys_in_preds/keys_in_preds.1prover 9) — **wrong** — what it says isn't always true
- `by_name_wrong` (test/wrong/language/maps/keys_in_preds/keys_in_preds.1prover 15) — **wrong** — what it says isn't always true
- `text_wrong` (test/wrong/language/library/copies.odin 5) — **wrong** — the return breaks 'ensures result == 2'
- `any_text_wrong` (test/wrong/language/library/copies.odin 9) — **wrong** — the return breaks 'ensures a[0] == old(a[0])'
- `sized_wrong` (test/wrong/language/library/copies.odin 12) — **wrong** — the return breaks 'ensures len(result) == n'
- `prefix_wrong` (test/wrong/language/library/library.odin 24) — **wrong** — what it says isn't always true
- `sum_wrong` (test/wrong/language/library/library.odin 25) — **wrong** — what it says isn't always true
- `is_inside_wrong` (test/wrong/language/library/library.odin 26) — **wrong** — what it says isn't always true
- `largest_wrong` (test/wrong/language/library/library.odin 6) — **wrong** — the return breaks 'ensures result == max_value(a)'
- `changed_wrong` (test/wrong/language/library/library.odin 14) — **wrong** — the return breaks 'ensures unchanged(a)'
- `same_wrong` (test/wrong/language/library/library.odin 18) — **wrong** — the return breaks 'ensures i == j'
- `add_wrong` (test/wrong/language/library/library.odin 21) — **wrong** — the return breaks 'ensures Zahl(result) == Zahl(a) + b'
- `again_wrong` (test/wrong/together/together.1prover 6) — **wrong** — what it says isn't always true
- `again2_wrong` (test/wrong/together/together.1prover 7) — **wrong** — what it says isn't always true
- `down_wrong` (test/wrong/together/together.1prover 10) — **not proved** — without up_wrong
- `up_wrong` (test/wrong/together/together.1prover 11) — **wrong** — what it says isn't always true
- `short_wrong` (test/wrong/together/together.1prover 14) — **wrong** — what it says isn't always true
- `long_wrong` (test/wrong/together/together.1prover 15) — **wrong** — what it says isn't always true
- `below_wrong` (test/wrong/together/together.1prover 18) — **wrong** — what it says isn't always true
- `below2_wrong` (test/wrong/together/together.1prover 19) — **wrong** — what it says isn't always true
- `first_wrong` (test/wrong/together/together.1prover 22) — **wrong** — what it says isn't always true
- `second_wrong` (test/wrong/together/together.1prover 23) — **wrong** — what it says isn't always true
- `third_wrong` (test/wrong/together/together.1prover 24) — **wrong** — what it says isn't always true
- `even_wrong` (test/wrong/together/together.1prover 28) — **not proved** — without first_wrong, never_even_wrong, never_odd_wrong, odd_wrong
- `odd_wrong` (test/wrong/together/together.1prover 29) — **not proved** — without below_wrong, even_wrong, never_even_wrong, never_odd_wrong
- `never_even_wrong` (test/wrong/together/together.1prover 30) — **not proved** — without even_wrong, never_odd_wrong, odd_wrong
- `never_odd_wrong` (test/wrong/together/together.1prover 31) — **not proved** — without even_wrong, never_even_wrong, odd_wrong
- `same_wrong` (test/wrong/together/together.1prover 50) — **wrong** — what it says isn't always true
- `all_same_wrong` (test/wrong/together/together.1prover 51) — **wrong** — what it says isn't always true
- `only_root_wrong` (test/wrong/complex/complex.odin 27) — **wrong** — what it says isn't always true
- `sizes_wrong` (test/wrong/complex/complex.odin 28) — **wrong** — what it says isn't always true
- `back_again_wrong` (test/wrong/complex/complex.odin 29) — **not proved** — maybe what it says isn't always true
- `ordered_wrong` (test/wrong/complex/complex.odin 30) — **wrong** — what it says isn't always true
- `mixed_wrong` (test/wrong/complex/complex.odin 31) — **not verified** — 'z' is complex64 and 'w' is Complex. In '#Real(z == w)' both are exact
- `half_wrong` (test/wrong/complex/complex.odin 32) — **not verified** — a real number is needed here, and '1/2' is the integer without the rest. Write '1.0/2'
- `closed_wrong` (test/wrong/complex/complex.odin 33) — **wrong** — what it says isn't always true
- `sum_wrong` (test/wrong/complex/complex.odin 5) — **wrong** — the return breaks 'ensures #Real result == a + b'
- `product_wrong` (test/wrong/complex/complex.odin 8) — **wrong** — the return breaks 'ensures #Real result == a * b'
- `quotient_wrong` (test/wrong/complex/complex.odin 12) — **wrong** — the return breaks 'ensures #Real result * b == a'
- `which_sign_wrong` (test/wrong/complex/complex.odin 15) — **wrong** — the return breaks 'ensures result == 1 + 1i'
- `size_wrong` (test/wrong/complex/complex.odin 18) — **wrong** — the return breaks 'ensures #Real result * result == real(z) * real(z) + imag(z) * imag(z)'
- `by_zero_wrong` (test/wrong/complex/complex.odin 21) — **not proved** — maybe there is a division by zero
- `narrower_wrong` (test/wrong/complex/complex.odin 24) — **wrong** — the return breaks 'ensures #Real result == z'
- `all_as_high_wrong` (test/wrong/language/heap_nodes/black_height/black_height.odin 50) — **not proved** — maybe what it says isn't always true
- `inside_wrong` (test/wrong/language/heap_nodes/black_height/black_height.odin 55) — **not proved** — maybe what it says isn't always true
- `different_wrong` (test/wrong/language/memory/memory.odin 40) — **wrong** — what it says isn't always true
- `free_wrong` (test/wrong/language/memory/memory.odin 41) — **not proved** — maybe what it says isn't always true
- `high_wrong` (test/wrong/language/memory/memory.odin 65) — **not proved** — maybe what it says isn't always true
- `array_wrong` (test/wrong/language/memory/memory.odin 66) — **wrong** — what it says isn't always true
- `lowest_wrong` (test/wrong/language/memory/memory.odin 7) — **wrong** — the return breaks 'ensures result == u8(n >> 24)'
- `kept_wrong` (test/wrong/language/memory/memory.odin 14) — **wrong** — the return breaks 'ensures result == n'
- `half_wrong` (test/wrong/language/memory/memory.odin 21) — **wrong** — the return breaks 'ensures result == w.number'
- `nothing_wrong` (test/wrong/language/memory/memory.odin 24) — **wrong** — the return breaks 'ensures 1 == 2'
- `change_wrong` (test/wrong/language/memory/memory.odin 28) — **wrong** — the return breaks 'ensures w.number == old(w.number)'
- `nan_wrong` (test/wrong/language/memory/memory.odin 31) — **wrong** — the return breaks 'ensures result.x == result.x'
- `one_wrong` (test/wrong/language/memory/memory.odin 34) — **wrong** — the return breaks 'ensures result.bits == 1'
- `all_wrong` (test/wrong/language/memory/memory.odin 37) — **wrong** — the return breaks 'ensures result'
- `variant_wrong` (test/wrong/language/memory/memory.odin 45) — **wrong** — the return breaks 'ensures result == 0'
- `kind_wrong` (test/wrong/language/memory/memory.odin 50) — **wrong** — the return breaks 'ensures result.kind == kind'
- `shift_wrong` (test/wrong/language/memory/memory.odin 53) — **wrong** — the return breaks 'ensures result.shift == n'
- `limit_wrong` (test/wrong/language/memory/memory.odin 56) — **wrong** — the return breaks 'ensures h.kind != 7'
- `by_hand_wrong` (test/wrong/language/memory/memory.odin 59) — **wrong** — the return breaks 'ensures result == 0'
- `size_wrong` (test/wrong/language/memory/memory.odin 62) — **wrong** — the return breaks 'ensures h.size == old(h.size)'
- `alternating_has_one_wrong` (test/wrong/language/types/limits/limits.1prover 7) — **not proved** — maybe what it says isn't always true
- `anything_wrong` (test/wrong/language/types/limits/limits.1prover 12) — **wrong** — what it says isn't always true
- `for_all_wrong` (test/wrong/language/types/limits/limits.1prover 17) — **wrong** — what it says isn't always true
- `grows_wrong` (test/wrong/language/types/limits/limits.1prover 22) — **not proved** — maybe what it says isn't always true
- `without_use_wrong` (test/wrong/language/types/limits/limits.1prover 28) — **not proved** — maybe what it says isn't always true
- `harmonic_wrong` (test/wrong/language/types/limits/limits.1prover 34) — **not proved** — maybe what it says isn't always true
- `one_missing_wrong` (test/wrong/language/heap_nodes/red_black_colors/red_black_colors.odin 50) — **not proved** — maybe what it says isn't always true
- `closed_wrong` (test/wrong/language/heap_nodes/red_black_colors/red_black_colors.odin 55) — **not proved** — maybe what it says isn't always true
- `rotate_left_wrong` (test/wrong/language/heap_nodes/red_black_colors/red_black_colors.odin 82) — **not proved** — search budget exhausted
- `still_black_wrong` (test/wrong/language/heap_nodes/red_black_colors/red_black_colors.odin 111) — **not proved** — maybe the return breaks 'ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)'
- `red_uncle_wrong` (test/wrong/language/heap_nodes/red_black_colors/red_black_colors.odin 126) — **not proved** — maybe the return breaks 'ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n)'
- `without_fixup_wrong` (test/wrong/language/heap_nodes/red_black_colors/red_black_colors.odin 139) — **not proved** — maybe a pointer is nil at its field 'color'
- `black_sibling_wrong` (test/wrong/language/heap_nodes/red_black_colors/red_black_colors.odin 148) — **not proved** — maybe the return breaks 'ensures exists lo, hi: int, n: Zahl :: lo < hi && below(result, result.parent, t.sentinel, lo, hi, n) && above(result, result.parent, t.sentinel, t.root, lo, hi, n + 1)'
- `one_more_is_a_float_wrong` (test/wrong/reals/reals.odin 18) — **wrong** — what it says isn't always true
- `rounded_twice_wrong` (test/wrong/reals/reals.odin 19) — **not proved** — maybe what it says isn't always true
- `less_than_a_million_wrong` (test/wrong/reals/reals.odin 85) — **wrong** — what it says isn't always true
- `square_grows_wrong` (test/wrong/reals/reals.odin 86) — **wrong** — what it says isn't always true
- `integer_half_wrong` (test/wrong/reals/reals.odin 87) — **not verified** — a real number is needed here, and '1/2' is the integer without the rest. Write '1.0/2'
- `other_point_wrong` (test/wrong/reals/reals.odin 89) — **wrong** — what it says isn't always true
- `nothing_between_wrong` (test/wrong/reals/reals.odin 90) — **wrong** — what it says isn't always true
- `no_root_at_all_wrong` (test/wrong/reals/reals.odin 97) — **not proved** — maybe what it says isn't always true
- `exact_sum_wrong` (test/wrong/reals/reals.odin 9) — **wrong** — the return breaks 'ensures #Real result == x + y'
- `half_of_the_error_wrong` (test/wrong/reals/reals.odin 15) — **wrong** — the return breaks 'ensures #Real abs(result - (x + y)) <= abs(x + y) / (1 << 54)'
- `written_tenth_wrong` (test/wrong/reals/reals.odin 23) — **wrong** — the return breaks 'ensures #Real result == 0.1'
- `below_a_tenth_wrong` (test/wrong/reals/reals.odin 30) — **wrong** — the return breaks 'ensures x == 0.1'
- `zero_by_zero_wrong` (test/wrong/reals/reals.odin 34) — **wrong** — the return breaks 'ensures !fp_is_nan(result)'
- `middle_wrong` (test/wrong/reals/reals.odin 40) — **wrong** — the return breaks 'ensures fp_is_finite(result)'
- `infinite_sum_wrong` (test/wrong/reals/reals.odin 46) — **wrong** — the return breaks 'ensures #Real result >= x || result >= y'
- `not_a_number_less_wrong` (test/wrong/reals/reals.odin 53) — **not proved** — it asks about NaN or infinity. With numbers that isn't known, and with the bits it isn't proved
- `in_brackets_wrong` (test/wrong/reals/reals.odin 60) — **wrong** — the return breaks 'ensures #Real x + 1 == x'
- `all_the_same_wrong` (test/wrong/reals/reals.odin 63) — **wrong** — the return breaks 'ensures forall x: f64 :: x == x'
- `which_zero_wrong` (test/wrong/reals/reals.odin 66) — **wrong** — the return breaks 'ensures !fp_is_negative_zero(x)'
- `half_is_above_zero_wrong` (test/wrong/reals/reals.odin 72) — **wrong** — the return breaks 'ensures #Real(result > 0)'
- `exact_total_wrong` (test/wrong/reals/reals.odin 79) — **wrong** — the return breaks 'ensures #Real(result == sum_of(a, len(a)))'
- `large_wrong` (test/wrong/reals/reals.odin 106) — **wrong** — the return breaks 'ensures result == 0'
- `one_is_lost_wrong` (test/wrong/reals/reals.odin 110) — **wrong** — the return breaks 'ensures #Real result == x + 1'
- `beside_an_int_wrong` (test/wrong/reals/reals.odin 114) — **wrong** — the return breaks 'ensures result == 0'
- `largest_wrong` (test/wrong/reals/reals.odin 121) — **wrong** — the return breaks 'ensures #Real result == a'
- `int_to_int_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 9) — **wrong** — what it says isn't always true
- `int_to_real_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 13) — **wrong** — what it says isn't always true
- `zahl_to_real_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 17) — **wrong** — what it says isn't always true
- `only_one_cast_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 21) — **wrong** — what it says isn't always true
- `byte_to_byte_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 25) — **wrong** — what it says isn't always true
- `enum_to_real_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 29) — **wrong** — what it says isn't always true
- `half_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 33) — **wrong** — what it says isn't always true
- `slice_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 37) — **wrong** — what it says isn't always true
- `changed_slice_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 42) — **wrong** — what it says isn't always true
- `array_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 47) — **wrong** — what it says isn't always true
- `two_arrays_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 51) — **wrong** — what it says isn't always true
- `field_of_element_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 55) — **wrong** — what it says isn't always true
- `element_of_field_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 60) — **wrong** — what it says isn't always true
- `complex_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 65) — **wrong** — what it says isn't always true
- `each_one_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 70) — **wrong** — what it says isn't always true
- `each_index_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 74) — **wrong** — what it says isn't always true
- `literal_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 78) — **wrong** — what it says isn't always true
- `smaller_one_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 82) — **wrong** — what it says isn't always true
- `one_of_two_wrong` (test/wrong/language/types/exact_elements/exact_elements.1prover 86) — **wrong** — what it says isn't always true
- `of_one_wrong` (test/wrong/language/clauses/bound_slices/bound_slices.odin 7) — **not proved** — maybe what it says isn't always true
- `first_wrong` (test/wrong/language/clauses/bound_slices/bound_slices.odin 11) — **not proved** — maybe what it says isn't always true
- `other_length_wrong` (test/wrong/language/clauses/bound_slices/bound_slices.odin 12) — **not proved** — maybe what it says isn't always true
- `a_list_wrong` (test/wrong/language/clauses/bound_slices/bound_slices.odin 13) — **not verified** — '[]int{1}' is a list, and 'sum_of' is about a slice of the code
- `same_name_wrong` (test/wrong/language/clauses/bound_slices/bound_slices.odin 19) — **not proved** — maybe the return breaks 'ensures forall a: []int :: sum_of(a) == 0'
- `all_positive_wrong` (test/wrong/language/clauses/bound_slices/bound_slices.odin 23) — **not proved** — maybe the return breaks 'ensures forall a: []int :: positive(a)'
- `escape_wrong` (test/wrong/language/proofs/proofs.1prover 4) — **wrong** — what it says isn't always true
- `false_wrong` (test/wrong/language/proofs/proofs.1prover 8) — **wrong** — what it says isn't always true
- `circle_wrong` (test/wrong/language/proofs/proofs.1prover 12) — **wrong** — what it says isn't always true
- `other_case_wrong` (test/wrong/language/proofs/proofs.1prover 16) — **wrong** — what it says isn't always true
- `let_wrong` (test/wrong/language/proofs/proofs.1prover 20) — **wrong** — what it says isn't always true
- `no_nat_wrong` (test/wrong/language/proofs/witnesses.1prover 4) — **wrong** — what it says isn't always true
- `too_large_wrong` (test/wrong/language/proofs/witnesses.1prover 8) — **not proved** — maybe what it says isn't always true
- `no_int_wrong` (test/wrong/language/proofs/witnesses.1prover 12) — **wrong** — what it says isn't always true
- `other_name_wrong` (test/wrong/language/proofs/witnesses.1prover 16) — **not proved** — maybe what it says isn't always true
- `in_one_case_wrong` (test/wrong/language/proofs/witnesses.1prover 21) — **wrong** — what it says isn't always true
- `cases_wrong` (test/wrong/language/proofs/witnesses.1prover 25) — **not proved** — maybe the 'assert a < b' fails
- `three_times_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 15) — **wrong** — what it says isn't always true
- `six_times_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 19) — **wrong** — what it says isn't always true
- `three_even_numbers_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 23) — **wrong** — what it says isn't always true
- `contradiction_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 27) — **not verified** — 'more_than_itself' can't be given away as a procedure, because it is used in its own definition
- `fits_in_an_int_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 33) — **not proved** — maybe what it says isn't always true
- `no_successor_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 38) — **not proved** — maybe what it says isn't always true
- `also_for_larger_ones_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 44) — **not proved** — maybe what it says isn't always true
- `also_for_negative_ones_wrong` (test/wrong/language/procedures/given_funcs/given_funcs.1prover 50) — **not proved** — maybe what it says isn't always true
- `same_wrong` (test/wrong/circles.odin 58) — **not proved** — without same1
- `down_wrong` (test/wrong/circles.odin 59) — **not proved** — without down
- `turn_wrong` (test/wrong/circles.odin 60) — **not proved** — without turn1
- `three_wrong` (test/wrong/circles.odin 61) — **not proved** — without three1
- `said_wrong` (test/wrong/circles.odin 62) — **not proved** — without said
- `swap_wrong` (test/wrong/circles.odin 63) — **not proved** — without swap1
- `typed1_wrong` (test/wrong/constants.odin 14) — **wrong** — the return breaks 'ensures result == 300'
- `typed2_wrong` (test/wrong/constants.odin 17) — **wrong** — the return breaks 'ensures result == 4_000_000_000'
- `typed3_wrong` (test/wrong/constants.odin 20) — **wrong** — the return breaks 'ensures result == 300'
- `typed4_wrong` (test/wrong/constants.odin 23) — **wrong** — the return breaks 'ensures result == 256'
- `big_wrong` (test/wrong/constants.odin 26) — **wrong** — the return breaks 'ensures result == 0'
- `one_wrong` (test/wrong/constants.odin 29) — **wrong** — the return breaks 'ensures result > 0'
- `power_wrong` (test/wrong/constants.odin 32) — **wrong** — the return breaks 'ensures result >= 1'
- `half_wrong` (test/wrong/constants.odin 35) — **wrong** — the return breaks 'ensures !result'
- `rune_wraps_wrong` (test/wrong/constants.odin 38) — **wrong** — the return breaks 'ensures result == 122 + 4_294_967_296'
- `one_bit_wrong` (test/wrong/constants.odin 41) — **wrong** — the return breaks 'ensures result != 0'
- `shifted_right_wrong` (test/wrong/constants.odin 44) — **wrong** — the return breaks 'ensures result == -1'
- `shifted_right2_wrong` (test/wrong/constants.odin 47) — **wrong** — the return breaks 'ensures result == 256'
- `rune_default_wrong` (test/wrong/constants.odin 52) — **not proved** — maybe the return breaks 'ensures result == 2147483697'
- `number_of_kind_wrong` (test/wrong/enums_and_literals.odin 9) — **wrong** — the return breaks 'ensures result == 0 || result == 1'
- `number_from_five_wrong` (test/wrong/enums_and_literals.odin 12) — **wrong** — the return breaks 'ensures result == 0 || result == 1'
- `number_of_member_wrong` (test/wrong/enums_and_literals.odin 15) — **wrong** — the return breaks 'ensures result == 0'
- `kind_with_number_wrong` (test/wrong/enums_and_literals.odin 20) — **wrong** — it stops here, there is no member with this number
- `thousand_wrong` (test/wrong/enums_and_literals.odin 23) — **wrong** — the return breaks 'ensures result'
- `thousand_constant_wrong` (test/wrong/enums_and_literals.odin 26) — **wrong** — the return breaks 'ensures result'
- `named_thousand_wrong` (test/wrong/enums_and_literals.odin 30) — **wrong** — the return breaks 'ensures result'
- `halves_wrong` (test/wrong/enums_and_literals.odin 33) — **wrong** — the return breaks 'ensures result'
- `one_more_wrong` (test/wrong/floats.odin 6) — **wrong** — what it says isn't always true
- `there_and_back_wrong` (test/wrong/floats.odin 7) — **wrong** — what it says isn't always true
- `written_number_wrong` (test/wrong/floats.odin 8) — **wrong** — what it says isn't always true
- `eighth_wrong` (test/wrong/floats.odin 9) — **wrong** — what it says isn't always true
- `tenths_wrong` (test/wrong/floats.odin 13) — **wrong** — the return breaks 'ensures result == 0.3'
- `divided_wrong` (test/wrong/floats.odin 16) — **wrong** — the return breaks 'ensures result * y == x'
- `sum_of_tenths_wrong` (test/wrong/floats.odin 19) — **wrong** — the return breaks 'ensures result == f64(n) / 10'
- `fourth_power_wrong` (test/wrong/floats.odin 26) — **not proved** — without down_wrong
- `elements_wrong` (test/wrong/foralls.odin 7) — **wrong** — the return breaks 'ensures forall v: int :: (exists i in 0..<len(a) :: a[i] == v) ==> v > 0'
- `twice_wrong` (test/wrong/foralls.odin 14) — **wrong** — the return breaks 'ensures forall v: int :: (exists i in 0..<len(a), j in 0..<len(a) :: i != j && a[i] == v && a[j] == v) ==> v == 0'
- `neighbours_wrong` (test/wrong/foralls.odin 23) — **wrong** — the return breaks 'ensures forall v: int :: (exists i in 0..<len(a), j in 0..<len(b) :: a[i] == v && b[j] == v + 1) ==> v < 0'
- `all_values_wrong` (test/wrong/foralls.odin 26) — **wrong** — the return breaks 'ensures forall v: int :: (exists i in 0..<len(a) :: a[i] == v) || v < 0'
- `large_value_wrong` (test/wrong/foralls.odin 29) — **wrong** — the return breaks 'ensures forall v: int :: !(exists i in 0..<len(a) :: a[i] == v && v > 5)'
- `last_place_wrong` (test/wrong/foralls.odin 32) — **wrong** — the return breaks 'ensures forall i in 0..=len(a) :: (0 if i < len(a) else 1) == 0'
- `before_last_wrong` (test/wrong/foralls.odin 38) — **wrong** — the return breaks 'ensures forall i in 0..<len(a) :: (1 if i < len(a) - 1 else 0) == 1'
- `from_below_wrong` (test/wrong/foralls.odin 41) — **wrong** — the return breaks 'ensures forall i in -1..<len(a) :: (0 if i >= 0 else 1) == 0'
- `inside_wrong` (test/wrong/foralls.odin 44) — **wrong** — the return breaks 'ensures forall i in 0..<len(a) :: forall j in i..<len(a) :: (0 if j > i else 1) == 0'
- `in_same_place_wrong` (test/wrong/foralls.odin 50) — **wrong** — the return breaks 'ensures forall i in 0..<len(a), j in 0..<len(a) :: i <= j ==> (0 if i < j else 1) == 0'
- `unlimited_wrong` (test/wrong/foralls.odin 53) — **wrong** — the return breaks 'ensures forall i in 0..<len(a), j: int :: (0 if j < len(a) else 1) == 0'
- `largest_wrong` (test/wrong/foralls.odin 56) — **wrong** — the return breaks 'ensures forall i: int :: i < n ==> (0 if i < n + 1 else 1) == 0'
- `one_more_wrong` (test/wrong/foralls.odin 63) — **wrong** — the return breaks 'ensures forall i: int :: i < n + 1 ==> (0 if i < n else 1) == 0'
- `other_side_wrong` (test/wrong/foralls.odin 66) — **wrong** — the return breaks 'ensures forall i: int :: i < n || (0 if i < n else 1) == 0'
- `somewhere_wrong` (test/wrong/foralls.odin 72) — **wrong** — the return breaks 'ensures exists i in 0..<len(a) :: (0 if i < len(a) else 1) == 0'
- `size_wrong` (test/wrong/foralls.odin 79) — **wrong** — the return breaks 'ensures forall i in 0..<len(a) :: (a[i] if a[i] > 0 else -a[i]) > 0'
- `large_wrong` (test/wrong/generic.odin 6) — **not proved** — maybe what it says isn't always true
- `first_wrong` (test/wrong/generic.odin 7) — **not proved** — maybe what it says isn't always true
- `long_wrong` (test/wrong/generic.odin 8) — **not proved** — without down_wrong
- `other_wrong` (test/wrong/generic.odin 18) — **wrong** — the return breaks 'ensures result == second_of(p)'
- `same_wrong` (test/wrong/generic.odin 21) — **wrong** — the return breaks 'ensures is_first(p, second_of(p))'
- `crossed_wrong` (test/wrong/generic.odin 24) — **wrong** — the return breaks 'ensures is_first(p, second_of(q))'
- `turned_wrong` (test/wrong/generic.odin 30) — **wrong** — the return breaks 'ensures second_of(result) == second_of(p)'
- `circle_wrong` (test/wrong/inductions.odin 6) — **wrong** — what it says isn't always true
- `circle2_wrong` (test/wrong/inductions.odin 7) — **wrong** — what it says isn't always true
- `three_wrong` (test/wrong/inductions.odin 8) — **wrong** — what it says isn't always true
- `halves_wrong` (test/wrong/inductions.odin 12) — **wrong** — what it says isn't always true
- `halves2_wrong` (test/wrong/inductions.odin 13) — **wrong** — what it says isn't always true
- `with_pred_wrong` (test/wrong/inductions.odin 14) — **not proved** — without down_wrong
- `chains_wrong` (test/wrong/inductions.odin 18) — **not proved** — without down_wrong
- `chain_and_number_wrong` (test/wrong/inductions.odin 19) — **not proved** — without down_wrong
- `swapped2_wrong` (test/wrong/inductions.odin 22) — **not proved** — without same_wrong
- `swapped3_wrong` (test/wrong/inductions.odin 23) — **not proved** — without same_wrong
- `at_both_wrong` (test/wrong/inductions.odin 25) — **wrong** — what it says isn't always true
- `sums_wrong` (test/wrong/inductions.odin 27) — **not proved** — without same_wrong
- `sums2_wrong` (test/wrong/inductions.odin 28) — **not proved** — without same_wrong
- `sum_of_naturals_wrong` (test/wrong/int_results.odin 10) — **not proved** — without same_wrong
- `the_same_sum_wrong` (test/wrong/int_results.odin 11) — **not proved** — without same_wrong
- `exact_sum_fits_wrong` (test/wrong/int_results.odin 12) — **not proved** — without same_wrong
- `next_is_larger_wrong` (test/wrong/int_results.odin 15) — **not proved** — maybe what it says isn't always true
- `fits_again_wrong` (test/wrong/int_results.odin 17) — **not proved** — maybe what it says isn't always true
- `fits_in_byte_wrong` (test/wrong/int_results.odin 19) — **not verified** — 'as_byte(x)' is u8 and 'x' is int, so one of them needs a conversion as in Odin, like int(as_byte(x))
- `byte_grows_wrong` (test/wrong/int_results.odin 21) — **not proved** — maybe what it says isn't always true
- `twice_half_wrong` (test/wrong/int_results.odin 23) — **not proved** — maybe what it says isn't always true
- `overflowing_sum_wrong` (test/wrong/int_results.odin 27) — **not proved** — without down_wrong
- `positive_sum_wrong` (test/wrong/int_results.odin 34) — **not proved** — without down_wrong
- `sum_divides_wrong` (test/wrong/loops.odin 6) — **not proved** — without down_wrong
- `double_divides_wrong` (test/wrong/loops.odin 7) — **not proved** — without down_wrong
- `product_divides_wrong` (test/wrong/loops.odin 8) — **not proved** — without down_wrong
- `half_wrong` (test/wrong/loops.odin 9) — **wrong** — what it says isn't always true
- `both_wrong` (test/wrong/loops.odin 10) — **not proved** — without down_wrong
- `combination_wrong` (test/wrong/loops.odin 11) — **not proved** — without down_wrong
- `swapped_wrong` (test/wrong/loops.odin 12) — **not proved** — without same_wrong
- `count_wrong` (test/wrong/loops.odin 13) — **not proved** — without same_wrong
- `near_wrong` (test/wrong/loops.odin 16) — **wrong** — what it says isn't always true
- `near2_wrong` (test/wrong/loops.odin 17) — **not proved** — maybe what it says isn't always true
- `near3_wrong` (test/wrong/loops.odin 18) — **not proved** — maybe what it says isn't always true
- `near4_wrong` (test/wrong/loops.odin 19) — **wrong** — what it says isn't always true
- `counter_wrong` (test/wrong/loops.odin 24) — **wrong** — the return breaks 'ensures a[0] == 0'
- `shadow_wrong` (test/wrong/loops.odin 28) — **wrong** — the return breaks 'ensures a[0] == 0'
- `step_wrong` (test/wrong/loops.odin 39) — **wrong** — the return breaks 'ensures a[0] == 0'
- `same_place_wrong` (test/wrong/loops.odin 49) — **wrong** — the return breaks 'ensures a[2] == 0'
- `all_of_them_wrong` (test/wrong/loops.odin 53) — **wrong** — the return breaks 'ensures a[1] == 0'
- `call_wrong` (test/wrong/loops.odin 62) — **wrong** — the return breaks 'ensures a[1] == 0'
- `outer_wrong` (test/wrong/loops.odin 74) — **wrong** — the return breaks 'ensures result[0] == 0'
- `rest_wrong` (test/wrong/loops.odin 82) — **wrong** — the return breaks 'ensures result == u'
- `early_wrong` (test/wrong/loops.odin 90) — **wrong** — the return breaks 'ensures result == n'
- `swap_wrong` (test/wrong/loops.odin 96) — **not proved** — without down_wrong
- `is_same_wrong` (test/wrong/loops.odin 100) — **wrong** — the return breaks 'ensures result ==> forall k in 0..<len(a) :: a[k] == b[k]'
- `old_in_requires_wrong` (test/wrong/old_in_requires.odin 10) — **not proved** — without down_wrong
- `max_literal_wrong` (test/wrong/operators.odin 8) — **wrong** — the return breaks 'ensures result == 256'
- `max_typed_wrong` (test/wrong/operators.odin 15) — **wrong** — the return breaks 'ensures result == 256'
- `min_literal_wrong` (test/wrong/operators.odin 22) — **wrong** — the return breaks 'ensures result == 256'
- `floor_wrong` (test/wrong/operators.odin 43) — **wrong** — it stops here, there is a division by zero
- `remainder_wrong` (test/wrong/operators.odin 46) — **wrong** — it stops here, there is a division by zero
- `literal_wrong` (test/wrong/operators.odin 49) — **wrong** — it stops here, there is a division by zero
- `typed_wrong` (test/wrong/operators.odin 52) — **wrong** — it stops here, there is a division by zero
- `clamp_wrong` (test/wrong/operators.odin 60) — **wrong** — it stops here, the lower limit of clamp is above the upper one
- `clamp2_wrong` (test/wrong/operators.odin 63) — **wrong** — it stops here, the lower limit of clamp is above the upper one
- `smallest_wrong` (test/wrong/operators.odin 66) — **wrong** — it stops here, the smallest number is divided by -1
- `in_place_wrong` (test/wrong/operators.odin 70) — **wrong** — it stops here, the smallest number is divided by -1
- `descent_wrong` (test/wrong/strings.odin 8) — **not proved** — without down_wrong
- `descent2_wrong` (test/wrong/strings.odin 9) — **not proved** — without down_wrong
- `empty_wrong` (test/wrong/strings.odin 12) — **not proved** — without down_wrong
- `empty2_wrong` (test/wrong/strings.odin 13) — **not proved** — without down_wrong
- `beyond_wrong` (test/wrong/strings.odin 14) — **not proved** — without down_wrong
- `length_wrong` (test/wrong/strings.odin 15) — **not proved** — without down_wrong
- `negative_wrong` (test/wrong/strings.odin 16) — **not proved** — without same_wrong
- `is_there` (test/wrong/strings.odin 35) — **not proved** — without down_wrong
- `none_is_less` (test/wrong/strings.odin 36) — **not proved** — without down_wrong
- `is_there_wrong` (test/wrong/strings.odin 38) — **not proved** — without down_wrong
- `none_is_less_wrong` (test/wrong/strings.odin 39) — **not proved** — without down_wrong
- `is_small_wrong` (test/wrong/strings.odin 40) — **not proved** — without down_wrong
- `minus_wrong` (test/wrong/wrong.odin 8) — **not proved** — without same_wrong
- `inside_wrong` (test/wrong/wrong.odin 10) — **not proved** — without same_wrong
- `inside2_wrong` (test/wrong/wrong.odin 11) — **not proved** — without same_wrong
- `inside3_wrong` (test/wrong/wrong.odin 12) — **not proved** — without same_wrong
- `inside4_wrong` (test/wrong/wrong.odin 13) — **not proved** — without same_wrong
- `part2_wrong` (test/wrong/wrong.odin 14) — **not proved** — without same_wrong
- `absurd_wrong` (test/wrong/wrong.odin 15) — **not proved** — without down_wrong
- `by_use_wrong` (test/wrong/wrong.odin 25) — **not proved** — without same_wrong
- `by_use2_wrong` (test/wrong/wrong.odin 26) — **not proved** — without same_wrong
- `by_use_s_wrong` (test/wrong/wrong.odin 27) — **not proved** — without same_wrong
- `by_pred_wrong` (test/wrong/wrong.odin 28) — **not proved** — without same_wrong
- `by_pred2_wrong` (test/wrong/wrong.odin 29) — **not proved** — without same_wrong
- `by_pred3_wrong` (test/wrong/wrong.odin 30) — **not proved** — without same_wrong
- `by_string_wrong` (test/wrong/wrong.odin 31) — **not proved** — without same_wrong
- `by_string2_wrong` (test/wrong/wrong.odin 32) — **not proved** — without same_wrong
- `by_forall_wrong` (test/wrong/wrong.odin 33) — **not proved** — without down_wrong
- `by_end_wrong` (test/wrong/wrong.odin 34) — **wrong** — what it says isn't always true
- `by_huge_wrong` (test/wrong/wrong.odin 35) — **wrong** — what it says isn't always true
- `by_beyond_wrong` (test/wrong/wrong.odin 36) — **wrong** — what it says isn't always true
- `by_low_wrong` (test/wrong/wrong.odin 37) — **not proved** — without same_wrong
- `by_low2_wrong` (test/wrong/wrong.odin 38) — **not proved** — without same_wrong
- `by_zahl_wrong` (test/wrong/wrong.odin 39) — **not proved** — without same_wrong
- `by_size_wrong` (test/wrong/wrong.odin 40) — **not proved** — without same_wrong
- `by_total_wrong` (test/wrong/wrong.odin 41) — **not proved** — without same_wrong
- `by_equal_wrong` (test/wrong/wrong.odin 42) — **not proved** — without same_wrong
- `by_equal2_wrong` (test/wrong/wrong.odin 43) — **not proved** — without same_wrong
- `untaken_wrong` (test/wrong/wrong.odin 52) — **not proved** — without down_wrong
- `untaken_s_wrong` (test/wrong/wrong.odin 53) — **not proved** — without down_wrong
- `untaken_nat_wrong` (test/wrong/wrong.odin 54) — **wrong** — what it says isn't always true
- `guarded_wrong` (test/wrong/wrong.odin 55) — **not proved** — without same_wrong
- `guarded2_wrong` (test/wrong/wrong.odin 56) — **not proved** — without same_wrong
- `use_nat_wrong` (test/wrong/wrong.odin 66) — **wrong** — what it says isn't always true
- `use_nat2_wrong` (test/wrong/wrong.odin 67) — **wrong** — what it says isn't always true
- `use_u8_wrong` (test/wrong/wrong.odin 68) — **wrong** — what it says isn't always true
- `pred_nat_wrong` (test/wrong/wrong.odin 69) — **wrong** — what it says isn't always true
- `pred_nat2_wrong` (test/wrong/wrong.odin 70) — **wrong** — what it says isn't always true
- `pred_nat3_wrong` (test/wrong/wrong.odin 71) — **wrong** — what it says isn't always true
- `chosen_wrong` (test/wrong/wrong.odin 72) — **wrong** — what it says isn't always true
- `ones_wrong` (test/wrong/wrong.odin 73) — **wrong** — what it says isn't always true
- `ones2_wrong` (test/wrong/wrong.odin 74) — **not proved** — maybe what it says isn't always true
- `exists_wrong` (test/wrong/wrong.odin 75) — **not proved** — maybe what it says isn't always true
- `forall_wrong` (test/wrong/wrong.odin 76) — **wrong** — what it says isn't always true
- `elements_wrong` (test/wrong/wrong.odin 77) — **wrong** — what it says isn't always true
- `proc_wrong` (test/wrong/wrong.odin 81) — **not proved** — without same_wrong
- `by_requires_wrong` (test/wrong/wrong.odin 87) — **not proved** — without same_wrong
- `branch_wrong` (test/wrong/wrong.odin 91) — **not proved** — without down_wrong
- `exact_wrong` (test/wrong/wrong.odin 99) — **not proved** — without down_wrong
- `in_branch_wrong` (test/wrong/wrong.odin 107) — **not proved** — without down_wrong
- `loop_wrong` (test/wrong/wrong.odin 117) — **not proved** — without same_wrong
- `string_branch_wrong` (test/wrong/wrong.odin 127) — **not proved** — without same_wrong
- `pop_wrong` (test/wrong/wrong.odin 136) — **wrong** — the return breaks 'ensures result >= 0'
- `append_wrong` (test/wrong/wrong.odin 147) — **not proved** — maybe the return breaks 'ensures result <= 100'
- `down_wrong` (test/wrong/wrong.odin 155) — **wrong** — the return breaks 'ensures result >= 0'
- `range_wrong` (test/wrong/wrong.odin 162) — **wrong** — the return breaks 'ensures result'
- `make_wrong` (test/wrong/wrong.odin 169) — **wrong** — the return breaks 'ensures result >= 0'
- `after_part_wrong` (test/wrong/wrong.odin 178) — **not proved** — without down_wrong
- `both_wrong` (test/wrong/wrong.odin 184) — **not proved** — without down_wrong
- `smallest_wrong` (test/wrong/wrong.odin 198) — **not proved** — without same_wrong
- `smallest2_wrong` (test/wrong/wrong.odin 202) — **not proved** — without same_wrong
- `smallest_text_wrong` (test/wrong/wrong.odin 206) — **not proved** — without down_wrong
- `second_wrong` (test/wrong/language/heap_nodes/found_lemmas/found_lemmas.odin 16) — **not proved** — maybe the return breaks 'ensures result == 0'
- `in_front_wrong` (test/wrong/language/heap_nodes/found_lemmas/found_lemmas.odin 20) — **not proved** — maybe the return breaks 'ensures sorted(result, 0)'
- `maybe_inside_wrong` (test/wrong/language/heap_nodes/found_lemmas/found_lemmas.odin 24) — **not proved** — maybe the return breaks 'ensures sorted(result, 0)'
- `with_a_parameter_wrong` (test/wrong/language/procedures/funcs_without_names/funcs_without_names.1prover 7) — **not proved** — maybe what it says isn't always true
- `under_a_forall_wrong` (test/wrong/language/procedures/funcs_without_names/funcs_without_names.1prover 9) — **wrong** — this is false, because the opposite is proved
- `constant_sum_wrong` (test/wrong/language/procedures/funcs_without_names/funcs_without_names.1prover 11) — **not proved** — maybe what it says isn't always true
- `other_sum_wrong` (test/wrong/language/procedures/funcs_without_names/funcs_without_names.1prover 14) — **not proved** — maybe what it says isn't always true
- `all_sums_wrong` (test/wrong/language/procedures/funcs_without_names/funcs_without_names.1prover 17) — **not proved** — maybe what it says isn't always true
- `one_more_wrong` (test/wrong/language/sums/sums.odin 7) — **not proved** — 'k + 1', calculated as int in 'twice(k + 1) == twice(k) + 2', can overflow
- `both_wrong` (test/wrong/language/sums/sums.odin 11) — **not proved** — 'a + 1', calculated as u8 in 'ensures a + 1 == Zahl(256)', can overflow
- `after_wrong` (test/wrong/language/sums/sums.odin 14) — **wrong** — the return breaks 'ensures Zahl(a + 1) == 256'
- `sum_wrong` (test/wrong/language/sums/sums.odin 17) — **not proved** — 'a + b', calculated as int in 'requires a + b <= Zahl(max(int))', can overflow
- `unguarded_wrong` (test/wrong/language/sums/sums.odin 20) — **not proved** — 'n + 1', calculated as int in 'ensures n + 1 > Zahl(n)', can overflow
- `no_circle_wrong` (test/wrong/language/heap_nodes/red_black/red_black.odin 19) — **not proved** — maybe what it says isn't always true
- `find_wrong` (test/wrong/language/heap_nodes/red_black/red_black.odin 28) — **not proved** — maybe a pointer is nil at its field 'key'
- `other_side_wrong` (test/wrong/language/heap_nodes/red_black/red_black.odin 39) — **not proved** — maybe the return breaks 'ensures result == t.sentinel'
- `around_wrong` (test/wrong/language/heap_nodes/red_black/red_black.odin 50) — **not verified** — 'at' isn't known here
- `rotate_left_wrong` (test/wrong/language/heap_nodes/red_black/red_black.odin 60) — **not proved** — maybe the return breaks 'ensures forall low, high: int :: old(bst(x, t.sentinel, low, high)) ==> bst(old(x.right), t.sentinel, low, high)'
- `only_the_root_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 21) — **not proved** — maybe what it says isn't always true
- `never_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 25) — **not proved** — maybe what it says isn't always true
- `left_too_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 29) — **not proved** — maybe what it says isn't always true
- `all_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 33) — **not proved** — maybe what it says isn't always true
- `no_tree_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 37) — **not proved** — maybe what it says isn't always true
- `no_circle_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 42) — **not proved** — maybe what it says isn't always true
- `not_all_true_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 46) — **not proved** — maybe what it says isn't always true
- `rotate_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 55) — **not proved** — maybe the return breaks 'ensures is_tree(result)'
- `twisted_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 64) — **not proved** — maybe the return breaks 'ensures bst(result, 0, 100)'
- `insert_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 74) — **not proved** — maybe the return breaks 'ensures bst(result, low, high)'
- `push_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 83) — **not proved** — maybe the return breaks 'ensures list(result)'
- `reverse_onto_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 87) — **not proved** — maybe 'invariant list(done)' isn't kept by an iteration
- `some_node_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 101) — **not proved** — maybe the return breaks 'ensures bst(x, 0, 100)'
- `circle_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 105) — **not proved** — maybe the return breaks 'ensures list(x)'
- `unset_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 109) — **not proved** — maybe the return breaks 'ensures until_flag(x)'
- `late_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 113) — **not proved** — maybe the return breaks 'ensures late(x)'
- `some_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 117) — **not proved** — maybe the return breaks 'ensures some(x, k)'
- `none_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 121) — **not proved** — maybe the return breaks 'ensures !some(x, k)'
- `nothing_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 125) — **not proved** — maybe the return breaks 'ensures false'
- `opposite_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 129) — **not proved** — maybe the return breaks 'ensures !list(x)'
- `walk_wrong` (test/wrong/language/heap_nodes/changed_trees/changed_trees.odin 133) — **not proved** — maybe an iteration makes nothing smaller
- `minus_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 67) — **wrong** — what it says isn't always true
- `arity_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 69) — **wrong** — what it says isn't always true
- `any_arity_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 70) — **wrong** — what it says isn't always true
- `ack_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 72) — **wrong** — what it says isn't always true
- `ack_is_strict_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 73) — **wrong** — what it says isn't always true
- `one_level_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 75) — **not proved** — maybe what it says isn't always true
- `least_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 77) — **wrong** — what it says isn't always true
- `somewhere_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 78) — **wrong** — what it says isn't always true
- `pair_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 79) — **wrong** — what it says isn't always true
- `fib_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 80) — **wrong** — what it says isn't always true
- `divides_factorial_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 83) — **wrong** — what it says isn't always true
- `prime_wrong` (test/wrong/primitive_recursion/primitive_recursion.odin 84) — **wrong** — what it says isn't always true
- `one_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 17) — **not proved** — maybe what it says isn't always true
- `two_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 21) — **not proved** — maybe what it says isn't always true
- `three_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 25) — **wrong** — what it says isn't always true
- `four_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 29) — **not proved** — maybe what it says isn't always true
- `five_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 33) — **not proved** — maybe what it says isn't always true
- `up_is_down_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 74) — **not proved** — proof search reached the 20000 ms work budget
- `walk_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 41) — **not proved** — maybe a pointer is nil at its field 'left_thread'
- `other_flag_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 49) — **not proved** — maybe 'invariant inside(root, node)' isn't kept by an iteration
- `cut_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 59) — **not proved** — search budget exhausted
- `first_wrong` (test/wrong/language/heap_nodes/threads/threads.odin 82) — **not proved** — search budget exhausted

</details>

Regenerate with `make verdicts`. For one folder use `python3 test/verdicts.py --only test/toccata/ropes`.
