# collections

What was in the way with `core:`, and what still is. What is proved is in the [README](README.md).

## Trusted

26 contracts are believed and not proved. Whoever uses them gets a note.

| | Why |
|---|---|
| `math`: `exp_f64`, `sqrt_f64`, `ln_f64`, `log2_f64` | functions with an error that nobody has proved here |
| `math/bits`: `mul_u64`, `div_u64` | the multiplication with 128 bits. `div_u32` isn't found within 8 seconds either |
| `math/rand`: `int_max`, `int_range` | random numbers |
| `slice`: `swap`, `sort`, `sort_by_runtime`, `sort_by_constant` | `swap` copies memory, and the sorts call it with a pointer to any type |
| `strings`: `index_byte`, `last_index_byte` | SIMD |
| `encoding/endian`: the twelve `unchecked_get_*` and `unchecked_put_*` | they read and write numbers through a pointer to the bytes. `get_*` and `put_*` are proved with them |

## Not possible yet

Tried again on 1 January 2027, after the changes of that day:

| Procedure | What 1prover says |
|---|---|
| `math`: `gcd`, `lcm` | `'abs' on these types isn't supported`. They are for any type of integers, and only the signed ones have a `-x` |
| `compress/deflate.compress_gzip_bound` | `size_of` of a struct with flags |
| `strings.rune_count`, `index` and others | a procedure of another package that has no contract yet |
| `bytes.buffer_write`: what is in the buffer | the contract only says how long it is |
| `strconv.parse_i64` and the others that read a number | nobody has written a contract |

These were on that list and are proved now: `floor_div` for every type of integers, `is_ascii_space`, the procedures of
`bytes.Buffer`, `from_be_u16` and its relatives, `rotate_left`, `bitfield_extract_u64`,
`bitfield_insert_u32` and, since, `bitfield_extract_u128`, `bitfield_insert_u128` and
`bitfield_insert_i128` in `math/bits`, plus `rough_sqrt` in `diff` and `rounded_integer` in
`strconv/decimal`. The last two on 1 January, and what they needed is the same in both: the loop
invariants say what the counters know. `rough_sqrt` keeps `r*r*rest <= n < r*r*(rest + 1)`, and
`rounded_integer` keeps `Zahl(n) < pow10(i)` in each of its two loops, which needs the digits to be
digits: `requires forall k in 0..<a.count :: '0' <= a.digits[k] && a.digits[k] <= '9'`. Without that
the accumulation `n*10 + d` can add 255 and nothing is kept. Its other precondition is
`a.decimal_point <= 19`; above that the multiplication overflows a `u64` and the library only guards
`> 20`.

`contains_rune` and `contains_space` are the ones left from that list, and now for a reason in the
clause language rather than in the code. In `for c in s` a contract can see `s` and `old(s)` but not
the element `c`, and nothing says that the string is empty when the loop ends:

```odin
contains_rune :: contract {
	ensures result == (exists i in 0..<len(s) :: rune(s[i]) == r)

	loop 1 {
		invariant forall j in 0..<(len(old(s)) - len(s)) :: rune(old(s)[j]) != r   // accepted
		invariant len(s) > 0 ==> rune(s[0]) == c                                  // 'c' isn't known here
	}
}
```

So "nothing was found in the prefix" can be said and the two returns can't use it: the `return true`
has no name for the index it found, and the `return false` has no fact that `s` is exhausted. An
element name and that end fact would give both procedures.

## What had to be solved

- **A library for the runs in the middle of `core:`.** It needs `core:fmt`, and that needs `core:math/bits`, so a library for `bits` needed itself. Now it's made from a copy of the package.
- **Arithmetic with unsigned numbers.** `(1 << 32) * hi + lo == ...` mixes types. With `Zahl(x)` on one side it's exact, and proved in 80 ms.
- **Generic procedures** like `contains` and `fill` ask for `is_disjoint` only if they write.
- **Results without a name** are `result0`, `result1` and so on.
- **A type of another package in a struct**, `i128`, `u128`, enums with a type and numbers, `distinct` types, a slice of an array: all of that was refused in December, and isn't any more.
