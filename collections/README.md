# Contracts for Odin's libraries

The `.1prover` files in here belong to procedures of `core:` and `base:`, as they are in the folder of your Odin. Nothing in there is changed. If your code calls one of them, 1prover uses its contract, and nobody has
to write anything.

```sh
./1prover collections -all
```

**240 procedures: 214 are proved, 26 are trusted.** The trusted ones, and what isn't possible yet, are in [FRICTIONS.md](FRICTIONS.md).

```
@(verify = "core:math/bits/bits.odin")
add_u64 :: contract {
	requires carry <= 1
	ensures sum + (1 << 64) * carry_out == Zahl(x) + y + carry && carry_out <= 1
}
```

Another one is a few lines: find the file with the same path in here or make it, write the contract, and run it. `checks/check_collections.py` has the list of all that have to be proved.

| Package | File | Proved | Trusted | |
|---|---|---:|---:|---|
| `base:runtime` | `internal.odin` | 6 | 0 | `align_forward_*`, `is_power_of_two_int/uint/uintptr` |
| `core:archive` | `internal.odin` | 4 | 0 | `_clean_member_path`, `_unix_type_bits`, `_dos_attributes_from_unix`, `_unix_mode_from_dos` |
| `core:archive` | `common.odin` | 1 | 0 | `_is_separator` |
| `core:bytes` | `bytes.odin` | 5 | 0 | `equal`, `has_prefix`, `has_suffix`, `is_null`, `is_space` |
| `core:bytes` | `buffer.odin` | 6 | 0 | `buffer_is_empty`, `buffer_length`, `buffer_reset`, `buffer_write`, `buffer_write_string`, `buffer_write_byte`: how long the buffer is, and after a string or one byte also what is in it |
| `core:compress/bzip2` | `compress.odin` | 4 | 0 | `compress_bound`, `writer_buffer_size`, `bzip2_level_block`, `bzip2_block_bound` |
| `core:compress/deflate` | `common.odin` | 2 | 0 | `log2`, `deflate_round_up_divide` |
| `core:compress/deflate` | `deflate.odin` | 3 | 0 | `compress_raw_bound`, `compress_zlib_bound`, `deflate_count_max` |
| `core:compress/lz4` | `compress.odin` | 1 | 0 | `lz4_length_extra` |
| `core:compress/shoco` | `shoco.odin` | 1 | 0 | `compress_bound` |
| `core:crypto/_aes/ct64` | `ghash.odin` | 1 | 0 | `rev64` |
| `core:crypto/_aes/ct64` | `ct64.odin` | 1 | 0 | `rotr32` |
| `core:crypto/sha2` | `sha2.odin` | 8 | 0 | `SHA256_F1-F4`, `SHA512_F1-F4` |
| `core:crypto/x509` | `name_constraints.odin` | 1 | 0 | `_ascii_lower` |
| `core:diff` | `compact.odin` | 1 | 0 | `line_indent` |
| `core:diff` | `diff.odin` | 1 | 0 | `changes_size` |
| `core:diff` | `myers.odin` | 2 | 0 | `box_size`, `rough_sqrt` |
| `core:encoding/endian` | `endian.odin` | 12 | 12 | `get_*` and `put_*` of 16, 32 and 64 bits; `unchecked_get_*` and `unchecked_put_*` (trusted, they write through a pointer of another type) |
| `core:encoding/hex` | `hex.odin` | 1 | 0 | `hex_digit` |
| `core:encoding/asn1` | `asn1.odin` | 2 | 0 | `universal`, `context_specific` |
| `core:hash` | `hash.odin` | 6 | 0 | `djb2`, `sdbm`, `fnv32_no_a`, `fnv32a`, `fnv64_no_a`, `fnv64a` |
| `core:math/bits` | `bits.odin` | 59 | 2 | `add`/`sub`/`mul`/`div` (u32/u64/uint), `from_be_*`, `to_le_*` and the others of their kind, `rotate_left*`, `is_power_of_two*`, `bitfield_*` incl. signed inserts; `mul_u64`, `div_u64` (trusted) |
| `core:math` | `math.odin` | 6 | 1 | `is_power_of_two`, `floor_div` for every type of integers, `sign_bit_i16/i32/i64/int` (proved), `log2_f64` (trusted) |
| `core:math` | `math_basic.odin` | 0 | 3 | `exp_f64`, `ln_f64`, `sqrt_f64` (all trusted) |
| `core:math/rand` | `rand.odin` | 0 | 2 | `int_max`, `int_range` (trusted) |
| `core:odin/parser` | `parser.odin` | 1 | 0 | `is_package_name_reserved` |
| `core:odin/tokenizer` | `tokenizer.odin` | 2 | 0 | `digit_val`, `keyword_hash` |
| `core:path/slashpath` | `path.odin` | 2 | 0 | `is_separator`, `is_abs` |
| `core:slice` | `slice.odin` | 11 | 1 | `is_empty`, `linear_search`, `contains`, `prefix_length`, `fill`, `reverse`, `length`, `first`, `last`, `suffix_length`, `get`; `swap` (trusted) |
| `core:slice` | `hodgepodge_sort.odin` | 1 | 0 | `hodgepodge_insertion_sort` |
| `core:slice` | `sort.odin` | 0 | 3 | `sort`, `sort_by_runtime`, `sort_by_constant` (trusted) |
| `core:strconv/decimal` | `decimal.odin` | 4 | 0 | `trim`, `assign`, `set`, `rounded_integer` |
| `core:strconv` | `integers.odin` | 1 | 0 | `is_integer_negative` |
| `core:strconv` | `strconv.odin` | 8 | 0 | `_digit_value`, `parse_bool`, `parse_int`, `parse_uint`, and `parse_i64` and `parse_u64` with a base or a prefix |
| `core:time` | `time.odin` | 13 | 0 | Five floating-point duration conversions from microseconds to hours, `diff`, `duration_nanoseconds`, `duration_truncate`, `clock_from_seconds`, `clock_from_duration`, `clock_from_time`, `precise_clock_from_time`, `precise_clock_from_duration` |
| `core:time/datetime` | `datetime.odin` | 1 | 0 | `day_of_week` |
| `core:time/datetime` | `internal.odin` | 3 | 0 | `sign`, `interval_mod`, `adjusted_remainder` |
| `core:time/datetime` | `validation.odin` | 1 | 0 | `is_leap_year` |
| `core:strings` | `strings.odin` | 8 | 2 | `has_prefix`, `has_suffix`, `is_null`, `is_space`, `is_ascii_space`, `_trim_cr`, `trim_prefix`, `trim_suffix`; `index_byte`, `last_index_byte` (trusted, SIMD bodies) |
| `core:text/match` | `strlib.odin` | 3 | 0 | `is_cont`, `utf8_prev`, `utf8_next` |
| `core:text/scanner` | `scanner.odin` | 4 | 0 | `position_is_valid`, `lower`, `is_decimal`, `is_hex` |
| `core:text/table` | `table.odin` | 1 | 0 | `ascii_width_proc` |
| `core:unicode/utf16` | `utf16.odin` | 10 | 0 | `is_surrogate`, `decode_surrogate_pair`, `encode_surrogate_pair`, `encode`, `encode_string`, `decode`, `rune_count_in_slice`, `decode_rune_in_string`, `rune_count_in_string`, `decode_to_utf8` |
| `core:unicode/utf8` | `utf8.odin` | 6 | 0 | `rune_start`, `valid_rune`, `rune_size`, `encode_rune`, `decode_rune_in_bytes`, `decode_rune_in_string` |
