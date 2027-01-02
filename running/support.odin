package support

import ff_builtin "base:builtin" // the user can have a max() or an append() too
import ff_runtime "base:runtime"
import ff_intrinsics "base:intrinsics"
import ff_libc "core:c/libc"
import ff_math "core:math"
import ff_fmt "core:fmt"
import ff_virtual "core:mem/virtual"
import ff_reflect "core:reflect"
import ff_strings "core:strings"
import ff_utf8 "core:unicode/utf8"

/*
This goes into the library that running.odin makes out of a package. An input is made out of a list of choices, where a smaller choice
always means something simpler. So a run is repeated with the same choices, and an example is made smaller by leaving some of them
out or making them smaller, whatever its type is. That is the idea of Hypothesis.
*/

FF_MOST_RUNS :: 20_000
FF_MOST_CHOICES :: 400
FF_MOST_STEPS :: 200_000
FF_STEPS_IF_ENDLESS :: 2_000 // after the first one, because it is known then
FF_MOST_DEPTH :: 2_000
FF_MOST_TIME :: 20

FF_State :: struct {
	run_context: ff_runtime.Context,
	choices: [dynamic]u64,
	at: int,
	random: u64,
	is_repeated, is_ieee: bool, // NaN and the infinities are tried too
	numbers: [dynamic]i128, // the ones in this input
	floats: [dynamic]f64,
	constants, given: []i128, // the ones in the code, and in examples of Z3
	float_constants: []f64,
	palette: [3]i128,

	watched, owner, depth, quiet, steps: int,
	is_lost: bool, // the clause says something about a[-1], or about all integers
	is_told: bool,
	is_in_input: bool,
	only_pure: bool, // no procedure in the input changes anything
	broken, round: int, // the first clause that is broken, and in which round of a loop
	line: int, // of the last call
	input, detail, result: string,
	overflow, overflow_in_requires, overflow_in_clause: int, // the first one in the code, the last one in what a requires says, the first one in this clause
	overflow_text, text_in_requires, text_in_clause: string,
	lengths: [dynamic]int, // which choices are the length of a slice
	wrong, known: []bool, // the guesses that aren't true, and the broken clauses that are reported already
	seen, lost: []int, // how often each clause was looked at, and how often that said nothing
	back: ff_libc.jmp_buf,
	most_steps: int,
	stopped, stopped_file: string, // the file if the line is one of this library
	stopped_line: int,
	arena: ff_virtual.Arena,
	began: int,
}

ff: FF_State

FF_Next :: enum { Stopped, Rejected, Done }
FF_Where_it_broke :: enum { Code, Requires, Clause }

FF_Broken_Report :: struct {
	broken, stopped_line, overflow, size: int,
	round: int,
	overflow_in: FF_Where_it_broke,
	runs, rejected, unsure: int,
	input, detail, result, stopped, stopped_file, overflow_text: string,
}

// Only the default model discards examples that leave the finite domain.
when ODIN_OS == .Windows {
	foreign import ff_ucrt "system:ucrt.lib"
	@(default_calling_convention = "c")
	foreign ff_ucrt {
		_clearfp :: proc() -> u32 ---
		_statusfp :: proc() -> u32 ---
	}
	ff_forget_floats :: proc() { _clearfp() }
	ff_has_no_number :: proc() -> bool { return !ff.is_ieee && _statusfp() & 0x1c != 0 }
} else {
	foreign import ff_libm "system:m"
	@(default_calling_convention = "c")
	foreign ff_libm {
		feclearexcept :: proc(flags: i32) -> i32 ---
		fetestexcept :: proc(flags: i32) -> i32 ---
	}
	FF_NO_NUMBER :: 1 | 4 | 8 when ODIN_ARCH == .amd64 || ODIN_ARCH == .i386 else 1 | 2 | 4 // invalid, divided by zero, too large
	ff_forget_floats :: proc() { feclearexcept(FF_NO_NUMBER) }
	ff_has_no_number :: proc() -> bool { return !ff.is_ieee && fetestexcept(FF_NO_NUMBER) != 0 }
}

ff_stop :: proc(why: string, line := 0) -> ! {
	ff.stopped = why if ff.broken != 0 || !ff_has_no_number() else ""
	if line != 0 do ff.stopped_line = line
	ff_libc.longjmp(&ff.back, 1)
}

ff_failed :: proc(prefix, message: string, loc: ff_runtime.Source_Code_Location) -> ! {
	context.allocator = ff_virtual.arena_allocator(&ff.arena)
	context.assertion_failure_proc = ff_failed
	if prefix == "unsatisfied ensure" do ff_stop("") // that is allowed, see 'ensure' in the clauses
	if ff_strings.has_suffix(loc.file_path, "ff_support.odin") || ff_strings.has_suffix(loc.file_path, "ff_reals.odin") do ff_stop("") // a mistake in here says nothing about the program
	ff.stopped_file = loc.file_path
	ff_stop(ff_fmt.aprintf("%s%s%s", prefix, ": " if message != "" else "", message), int(loc.line))
}

// In the lines of the code. If something stops at a nil pointer then nobody else knows where.
ff_step :: #force_inline proc() {
	ff.steps += 1
	if ff.steps & 255 == 0 && (ff.steps > ff.most_steps || ff_used() - ff.began > FF_MOST_TIME) do ff_end_endless()
}

// A clause can also take too long, and that says nothing.
ff_end_endless :: proc() -> ! {
	if ff.quiet == 0 do ff.stopped = FF_ENDLESS
	else do ff.stopped = ""
	ff.stopped_line = 0
	ff_libc.longjmp(&ff.back, 1)
}

FF_ENDLESS :: "is still running"

// Choices ----------------------------------------------------------------------------------------------------------------------

ff_choose :: proc(count: u64) -> u64 {
	if ff.at == ff_builtin.len(ff.choices) {
		if ff.at >= FF_MOST_CHOICES do return 0
		ff.random ~= ff.random << 13
		ff.random ~= ff.random >> 7
		ff.random ~= ff.random << 17
		ff_runtime.append(&ff.choices, 0 if ff.is_repeated else (ff.random >> 8) % count)
	}
	choice := ff.choices[ff.at] % count
	ff.at += 1
	return choice
}

ff_number :: proc(low, high: i128) -> (n: i128) {
	// Only three of the given numbers for each input, two of them large, and sums of what is there. So the same ones come again and again.
	if ff_builtin.len(ff.given) > 0 && ff_builtin.len(ff.numbers) == 0 do for &one, i in ff.palette {
		large := ff.given[ff_builtin.len(ff.given) / 2 if i > 0 else 0:]
		one = large[ff_choose(u64(ff_builtin.len(large)))]
	}
	kind := ff_choose(20) if ff_builtin.len(ff.given) == 0 else ff_choose(100)
	if kind >= 20 && kind < 40 && ff_builtin.len(ff.numbers) > 0 do kind = 14 + kind % 2
	switch kind {
	case 20..<100: n = ff.palette[ff_choose(ff_builtin.len(ff.palette))]
	case 0..=8: n = i128(ff_choose(8))
	case 9:     n = -i128(ff_choose(8))
	case 10:    n = i128(ff_choose(100))
	case 11..=13: if ff_builtin.len(ff.numbers) > 0 {
		n = ff.numbers[ff_choose(u64(ff_builtin.len(ff.numbers)))]
		if kind == 12 do n += 1 - i128(ff_choose(3))
		if kind == 13 do n = -n
	}
	case 14, 15: if ff_builtin.len(ff.numbers) > 0 { // a sum that overflows is one too
		a, b := ff.numbers[ff_choose(u64(ff_builtin.len(ff.numbers)))], ff.numbers[ff_choose(u64(ff_builtin.len(ff.numbers)))]
		n = a + b if kind == 14 else a - b
		if n < low || n > high do n = (n - low) %% (high - low + 1) + low
	}
	case 16: if ff_builtin.len(ff.constants) > 0 do n = ff.constants[ff_choose(u64(ff_builtin.len(ff.constants)))] + 1 - i128(ff_choose(3))
	case 17: n = high - i128(ff_choose(4))
	case 18: n = low + i128(ff_choose(4))
	case 19: n = high / i128(ff_choose(3) + 2) + i128(ff_choose(4))
	}
	if n < low || n > high do n = ff_builtin.clamp(i128(ff_choose(4)), low, high)
	ff_runtime.append(&ff.numbers, n)
	return n
}

// Small whole numbers, eighths, and the ones where something is rounded: 1e17 + 1 is 1e17.
ff_float :: proc(size: int) -> (x: f64) {
	// Keep edge cases in the replayable choice stream. In particular,
	// shrinking a failing division may reach either sign of zero.
	if ff.is_ieee {
		if ff_choose(4) == 0 {
			switch ff_choose(9) {
			case 0: return 0
			case 1: return transmute(f64)u64(1<<63)
			case 2: return transmute(f64)u64(0x7ff8_0000_0000_0000)
			case 3: return transmute(f64)u64(0x7ff0_0000_0000_0000)
			case 4: return transmute(f64)u64(0xfff0_0000_0000_0000)
			case 5: return f64(ff_builtin.max(f16)) if size == 2 else f64(ff_builtin.max(f32)) if size == 4 else ff_builtin.max(f64)
			case 6: return f64(ff_builtin.min(f16)) if size == 2 else f64(ff_builtin.min(f32)) if size == 4 else ff_builtin.min(f64)
			case 7: return f64(transmute(f16)u16(1)) if size == 2 else f64(transmute(f32)u32(1)) if size == 4 else transmute(f64)u64(1)
			case 8: return f64(transmute(f16)u16(1<<10)) if size == 2 else f64(transmute(f32)u32(1<<23)) if size == 4 else transmute(f64)u64(1<<52)
			}
		}
	}
	ROUNDED := [?]f64{0.1, 0.2, 0.3, 0.7, 1.0 / 3, 1e16, 1 << 53, 1 << 24, 1e17, 1e-17, 1e-200}
	switch kind := ff_choose(16); kind {
	case 0..=5:   x = f64(ff_choose(9))
	case 6, 7:    x = f64(ff_choose(64)) / 8
	case 8..=10:  x = ROUNDED[ff_choose(ff_builtin.len(ROUNDED))]
	case 11..=13: if ff_builtin.len(ff.floats) > 0 {
		x = ff.floats[ff_choose(u64(ff_builtin.len(ff.floats)))]
		if kind == 12 do x = ff_math.nextafter(x, 1e300)
		if kind == 13 do x += 1
	}
	case 14:      if ff_builtin.len(ff.float_constants) > 0 do x = ff.float_constants[ff_choose(u64(ff_builtin.len(ff.float_constants)))]
	case 15:      x = f64(ff_choose(1 << 20)) / f64(ff_choose(1000) + 1)
	}
	if ff_choose(3) == 2 do x = -x
	ff_runtime.append(&ff.floats, x)
	return x
}

ff_make :: proc(place: ^$T, depth := 0) { ff_fill(place, ff_builtin.type_info_of(T), depth) }
ff_make_natural :: proc(place: ^$T) { ff_fill(place, ff_builtin.type_info_of(T), 0, true) }

// A tree in a clause can have trees in it, and in Odin they are in one of these.
ff_Box :: struct($T: typeid) { inside: ^T }
ff_box :: proc($T: typeid, value: T) -> ff_Box(T) { return {ff_runtime.new_clone(value)} }
ff_put_into :: proc(place: ^ff_Box($T), value: T) { place.inside = ff_runtime.new_clone(value) }
ff_out :: proc{ff_out_of_box, ff_out_of_other}
ff_out_of_box :: proc(box: ff_Box($T)) -> (value: T) {
	if box.inside != nil do return box.inside^
	ff_lose()
	return
}
ff_out_of_other :: proc(value: $T) -> T where !ff_intrinsics.type_is_specialization_of(T, ff_Box) { return value }
ff_is_box :: proc(info: ^ff_runtime.Type_Info) -> bool {
	named, is_named := info.variant.(^ff_runtime.Type_Info_Named)
	return is_named && ff_strings.has_prefix(named.name, "ff_Box")
}

ff_inside_box :: proc(info: ^ff_runtime.Type_Info) -> ^ff_runtime.Type_Info {
	return ff_runtime.type_info_base(info).variant.(^ff_runtime.Type_Info_Struct).types[0].variant.(^ff_runtime.Type_Info_Pointer).elem
}

// How many boxes there are one in another at least
ff_height :: proc(info: ^ff_runtime.Type_Info, depth := 0) -> (height: int) {
	if ff_is_box(info) do return ff_height(ff_inside_box(info), depth + 1) if depth < 3 else depth
	height = depth
	#partial switch v in ff_runtime.type_info_base(info).variant {
	case ^ff_runtime.Type_Info_Struct: for i in 0..<int(v.field_count) do height = ff_builtin.max(height, ff_height(v.types[i], depth))
	case ^ff_runtime.Type_Info_Union: if v.no_nil {
		height = ff_builtin.max(int)
		for variant in v.variants do height = ff_builtin.min(height, ff_height(variant, depth))
	}
	}
	return
}

// A Nat or a Zahl: mostly small, but sometimes where the types of Odin end
ff_exact :: proc(natural: bool) -> (n: i128) {
	switch way := ff_choose(32); {
	case way == 31:
		bits := [?]uint{63, 8, 31, 32, 64}
		n = (i128(1) << bits[ff_choose(5)]) + i128(ff_choose(3)) - 1
	case way >= 28: n = i128(ff_choose(40))
	case:           n = i128(ff_choose(9))
	}
	return -n if !natural && ff_choose(3) == 2 else n
}

ff_fill :: proc(data: rawptr, info: ^ff_runtime.Type_Info, depth: int, natural := false) {
	if info.id == FF_Real {
		(^FF_Real)(data)^ = ff_real(ff_float(8))
		return
	}
	is_box := ff_is_box(info)
	info := ff_runtime.type_info_base(info)
	at :: proc(data: rawptr, offset: int) -> rawptr { return rawptr(uintptr(data) + uintptr(offset)) }
	#partial switch v in info.variant {
	case ^ff_runtime.Type_Info_Integer, ^ff_runtime.Type_Info_Rune:
		if info.size == 16 {
			if number, is_integer := v.(^ff_runtime.Type_Info_Integer); is_integer && !number.signed {
				n := u128(ff_exact(true))
				switch ff_choose(16) {
				case 12: n = 1 << 127
				case 13: n = (1 << 127) - 1
				case 14: n = ff_builtin.max(u128) - 1
				case 15: n = ff_builtin.max(u128)
				}
				(^u128)(data)^ = n
				return
			}
			// A machine i128 can reach either endpoint. Keep the small cases
			// used for mathematical parameters and shrink towards them first.
			n := ff_exact(natural)
			switch ff_choose(16) {
			case 12: if !natural do n = ff_builtin.min(i128)
			case 13: if !natural do n = ff_builtin.min(i128) + 1
			case 14: n = ff_builtin.max(i128) - 1
			case 15: n = ff_builtin.max(i128)
			}
			(^i128)(data)^ = n
			return
		}
		is_signed := false
		if number, is_number := v.(^ff_runtime.Type_Info_Integer); is_number do is_signed = number.signed
		bits := uint(ff_builtin.min(info.size, 8) * 8)
		low, high := -(i128(1) << (bits - 1)) if is_signed else 0, i128(1) << (bits - 1 if is_signed else bits) - 1
		n := ff_number(0 if natural else low, high)
		ff_runtime.mem_copy(data, &n, info.size)
	case ^ff_runtime.Type_Info_Boolean: (^b8)(data)^ = ff_choose(2) == 1
	case ^ff_runtime.Type_Info_Float:
		switch x := ff_float(info.size); info.size {
		case 2: (^f16)(data)^ = f16(x)
		case 4: (^f32)(data)^ = f32(x)
		case 8: (^f64)(data)^ = x
		}
	case ^ff_runtime.Type_Info_Enum:
		n := i128(v.values[ff_choose(u64(ff_builtin.len(v.values)))])
		ff_runtime.mem_copy(data, &n, info.size)
	case ^ff_runtime.Type_Info_Bit_Set:
		n: u128
		has_all := ff_choose(12) == 11
		for i in 0..=uint(v.upper - v.lower) do if has_all || ff_choose(3) == 2 do n |= 1 << i
		ff_runtime.mem_copy(data, &n, info.size)
	case ^ff_runtime.Type_Info_String:
		if v.is_cstring {
			TEXTS := [?]cstring{nil, "", "a", "ab", "b a", "Aπ", "0", "abab"}
			(^cstring)(data)^ = TEXTS[ff_choose(ff_builtin.len(TEXTS))]
			return
		}
		// Include valid multibyte runes and invalid UTF-8 in the input space.
		switch ff_choose(24) {
		case 21: (^string)(data)^ = "Aπ🦀"; return
		case 22: (^string)(data)^ = "\xff"; return
		case 23: (^string)(data)^ = "€"; return
		case 19, 20: (^string)(data)^ = ff_texts[ff_choose(u64(ff_builtin.len(ff_texts)))]; return
		}
		USUAL := "ab c01()"
		letters := ff_runtime.make([]byte, int(ff_choose(9)))
		for &letter in letters {
			i := ff_choose(u64(ff_builtin.len(USUAL) + 2 * ff_builtin.len(ff_letters)))
			letter = USUAL[i] if i < 8 else u8(ff_letters[(i - 8) / 2] & 127)
		}
		(^string)(data)^ = string(letters)
	case ^ff_runtime.Type_Info_Array: for i in 0..<v.count do ff_fill(at(data, i * v.elem_size), v.elem, depth, natural)
	case ^ff_runtime.Type_Info_Enumerated_Array: for i in 0..<v.count do ff_fill(at(data, i * v.elem_size), v.elem, depth, natural)
	case ^ff_runtime.Type_Info_Slice, ^ff_runtime.Type_Info_Dynamic_Array:
		element: ^ff_runtime.Type_Info
		if list, is_list := v.(^ff_runtime.Type_Info_Slice); is_list do element = list.elem
		else do element = v.(^ff_runtime.Type_Info_Dynamic_Array).elem
		is_flat := ff_is_flat(element)
		ff_runtime.append(&ff.lengths, ff.at)
		count := int(ff_choose(7 if is_flat || depth == 0 else 4)) if is_flat || depth <= 4 else 0
		bytes, _ := ff_runtime.mem_alloc_bytes(ff_builtin.max(count, 1) * element.size, ff_builtin.max(element.align, 1))
		are_equal := ff_choose(5) == 4 // many a requires needs that, or that they are sorted
		for i in 0..<count {
			if are_equal && i > 0 do ff_runtime.mem_copy(at(ff_builtin.raw_data(bytes), i * element.size), ff_builtin.raw_data(bytes), element.size)
			else do ff_fill(at(ff_builtin.raw_data(bytes), i * element.size), element, depth if is_flat else depth + 1, natural)
		}
		if _, is_number := ff_runtime.type_info_base(element).variant.(^ff_runtime.Type_Info_Integer); is_number && element.size == 8 {
			numbers := (cast([^]int)ff_builtin.raw_data(bytes))[:count]
			is_sorted := ff_choose(3) == 2
			if is_sorted do for i in 1..<count do for j := i; j > 0 && numbers[j] < numbers[j-1]; j -= 1 do numbers[j], numbers[j-1] = numbers[j-1], numbers[j]
		}
		if _, is_list := v.(^ff_runtime.Type_Info_Slice); is_list do (^ff_runtime.Raw_Slice)(data)^ = {ff_builtin.raw_data(bytes), count}
		else do (^ff_runtime.Raw_Dynamic_Array)(data)^ = {ff_builtin.raw_data(bytes), count, ff_builtin.max(count, 1), context.allocator}
	case ^ff_runtime.Type_Info_Pointer:
		if v.elem == nil || depth > 4 || ff_choose(3) == 0 do return
		bytes, _ := ff_runtime.mem_alloc_bytes(ff_builtin.max(v.elem.size, 1), ff_builtin.max(v.elem.align, 1))
		ff_fill(ff_builtin.raw_data(bytes), v.elem, depth + 1, natural)
		(^rawptr)(data)^ = ff_builtin.raw_data(bytes)
	case ^ff_runtime.Type_Info_Procedure: // one of the package, or nil
		count := 1
		for i := 0;; i += 1 {
			id, value, _, is_pure := ff_procedure(i)
			if id == nil do return
			if ff.only_pure && !is_pure || !ff_reflect.are_types_identical(ff_builtin.type_info_of(id), info) do continue
			count += 1
			if ff_choose(u64(count)) != 0 do (^rawptr)(data)^ = value
		}
	case ^ff_runtime.Type_Info_Struct:
		if is_box {
			inside := v.types[0].variant.(^ff_runtime.Type_Info_Pointer).elem
			bytes, _ := ff_runtime.mem_alloc_bytes(ff_builtin.max(inside.size, 1), ff_builtin.max(inside.align, 1))
			ff_fill(ff_builtin.raw_data(bytes), inside, depth + 1, natural)
			(^rawptr)(data)^ = ff_builtin.raw_data(bytes)
			return
		}
		for i in 0..<int(v.field_count) do ff_fill(at(data, int(v.offsets[i])), v.types[i], depth, natural || v.tags[i] == "natural")
	case ^ff_runtime.Type_Info_Matrix: for j in 0..<v.column_count do for i in 0..<v.row_count do ff_fill(at(data, (j * v.elem_stride + i) * v.elem_size), v.elem, depth, natural)
	case ^ff_runtime.Type_Info_Complex: for i in 0..<2 {
		switch x := ff_float(info.size / 2); info.size {
		case 4:  (^[2]f16)(data)[i] = f16(x)
		case 8:  (^[2]f32)(data)[i] = f32(x)
		case 16: (^[2]f64)(data)[i] = x
		}
	}
	case ^ff_runtime.Type_Info_Bit_Field: ff_fill(data, v.backing_type, depth)
	case ^ff_runtime.Type_Info_Union:
		variant := int(ff_choose(u64(ff_builtin.len(v.variants)) + (0 if v.no_nil else 1)))
		if depth > 4 && !v.no_nil do variant = ff_builtin.min(variant, 1)
		if depth > 4 && v.no_nil do for other, i in v.variants do if ff_height(other) < ff_height(v.variants[variant]) do variant = i
		if !v.no_nil && variant == 0 do return
		ff_fill(data, v.variants[variant if v.no_nil else variant - 1], depth, natural)
		ff_runtime.mem_copy(at(data, int(v.tag_offset)), &variant, v.tag_type.size)
	}
}

// A requires says which length it has, so it gets that one: the same elements again and again
ff_fit :: proc{ff_fit_slice, ff_fit_dynamic, ff_fit_number}
ff_fit_slice :: proc(place: ^$T/[]$E, length: $L) {
	if ff.is_lost || i128(length) == i128(ff_builtin.len(place)) || length < 0 || i128(length) > 1 << 16 do return
	fitting := ff_runtime.make([]E, int(length))
	for &e, i in fitting do if ff_builtin.len(place) > 0 do e = place[i % ff_builtin.len(place)]
	place^ = T(fitting)
}
ff_fit_dynamic :: proc(place: ^$T/[dynamic]$E, length: $L) {
	part := place[:]
	ff_fit_slice(&part, length)
	ff_runtime.clear(place)
	ff_runtime.append(place, ..part)
}
ff_fit_number :: proc(place: ^$T, number: $N) where T == FF_Real || ff_intrinsics.type_is_numeric(T) {
	if ff.is_lost do return
	when T == FF_Real do place^ = ff_real(number)
	else when N != FF_Real do place^ = T(number)
	else when ff_intrinsics.type_is_float(T) do place^ = ff_rounded(T, number)
	else do place^ = T(ff_about(number))
	// Equality constrains the magnitude of zero, but leaves its sign free.
	when ff_intrinsics.type_is_float(T) do if ff.is_ieee && place^ == 0 && ff_choose(2) != 0 do place^ = -place^
}

ff_make_map :: proc(place: ^map[$K]$V) {
	for _ in 0..<ff_choose(5) {
		key: K
		value: V
		ff_make(&key)
		ff_make(&value)
		place[key] = value
	}
}

// Values in clauses ------------------------------------------------------------------------------------------------------------

ff_lose :: #force_inline proc() { ff.is_lost = true }
ff_quotient :: #force_inline proc(a, b: i128) -> i128 { return a / b if b != 0 else 0 }

ff_same :: proc{ff_same_simple, ff_same_any, ff_same_mixed}
ff_same_mixed :: proc(a: $A, b: $B) -> bool where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return i128(a) == i128(b) }

// A u8 and an int in the same clause are calculated exactly.
// A three-way comparison would mistake unordered operands for equality.
ff_less :: proc{ff_less_same, ff_less_mixed}
ff_less_same :: proc(a, b: $T, inclusive: bool) -> bool where ff_builtin.size_of(T) > 0 {
	when T == FF_Real do return ff_exact_less(a, b, inclusive)
	else do return a <= b if inclusive else a < b
}
ff_less_mixed :: proc(a: $A, b: $B, inclusive: bool) -> bool where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return ff_less_same(i128(a), i128(b), inclusive) }

ff_fp_is_nan :: proc(x: $T) -> bool where ff_intrinsics.type_is_float(T) { return ff_math.is_nan(x) }
ff_fp_is_inf :: proc(x: $T) -> bool where ff_intrinsics.type_is_float(T) { return ff_math.is_inf(x) }
ff_fp_is_finite :: proc(x: $T) -> bool where ff_intrinsics.type_is_float(T) { return !ff_math.is_nan(x) && !ff_math.is_inf(x) }
ff_fp_is_negative_zero :: proc(x: $T) -> bool where ff_intrinsics.type_is_float(T) { return x == 0 && ff_math.sign_bit(x) }

ff_sum :: proc{ff_sum_same, ff_sum_strings, ff_sum_mixed}
ff_sum_same :: proc(a, b: $T) -> T where !ff_intrinsics.type_is_string(T) { when T == i128 do return ff_plus(a, b); else when T == FF_Real || T == FF_Complex do return ff_exact_sum(a, b); else do return a + b }
ff_sum_strings :: proc(a, b: string) -> string { return ff_strings.concatenate({a, b}) }
ff_sum_mixed :: proc(a: $A, b: $B) -> i128 where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return ff_plus(i128(a), i128(b)) }
ff_difference :: proc{ff_difference_same, ff_difference_mixed}
ff_difference_same :: proc(a, b: $T) -> T where ff_builtin.size_of(T) > 0 { when T == i128 do return ff_minus(a, b); else when T == FF_Real || T == FF_Complex do return ff_exact_difference(a, b); else do return a - b }
ff_difference_mixed :: proc(a: $A, b: $B) -> i128 where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return ff_minus(i128(a), i128(b)) }
ff_product :: proc{ff_product_same, ff_product_mixed, ff_product_of_matrices, ff_product_with_column, ff_product_with_row}
ff_product_of_matrices :: proc(a: matrix[$R, $I]$E, b: matrix[I, $C]E) -> matrix[R, C]E { return a * b }
ff_product_with_column :: proc(a: matrix[$R, $I]$E, b: [I]E) -> [R]E { return a * b }
ff_product_with_row :: proc(a: [$I]$E, b: matrix[I, $C]E) -> [C]E { return a * b }
ff_product_same :: proc(a, b: $T) -> T where !ff_intrinsics.type_is_matrix(T) { when T == i128 do return ff_times(a, b); else when T == FF_Real || T == FF_Complex do return ff_exact_product(a, b); else do return a * b }
ff_product_mixed :: proc(a: $A, b: $B) -> i128 where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return ff_times(i128(a), i128(b)) }

ff_count_ones :: proc(a: $T) -> T { return ff_intrinsics.count_ones(a) }
ff_byte_swap :: proc(a: $T) -> T { return ff_intrinsics.byte_swap(a) }
ff_count_trailing_zeros :: proc(a: $T) -> T { return ff_intrinsics.count_trailing_zeros(a) }
ff_count_leading_zeros :: proc(a: $T) -> T { return ff_intrinsics.count_leading_zeros(a) }

ff_same_simple :: #force_inline proc(a, b: $T) -> bool where ff_intrinsics.type_is_numeric(T) || ff_intrinsics.type_is_boolean(T) || ff_intrinsics.type_is_enum(T) || ff_intrinsics.type_is_string(T) || ff_intrinsics.type_is_bit_set(T) { return a == b }

// A clause means what is in them, also for slices and behind pointers.
ff_same_any :: proc(a, b: $T) -> bool where !ff_intrinsics.type_is_numeric(T) && !ff_intrinsics.type_is_boolean(T) && !ff_intrinsics.type_is_enum(T) && !ff_intrinsics.type_is_string(T) && !ff_intrinsics.type_is_bit_set(T) {
	when ff_intrinsics.type_is_map(T) {
		if ff_builtin.len(a) != ff_builtin.len(b) do return false
		for key, value in a do if key not_in b || !ff_same(value, b[key]) do return false
		return true
	} else {
		a, b := a, b
		return ff_same_data(&a, &b, ff_builtin.type_info_of(T), 0)
	}
}

ff_same_data :: proc(a, b: rawptr, info: ^ff_runtime.Type_Info, depth: int) -> bool {
	if info.id == FF_Real do return ff_exact_same((^FF_Real)(a)^, (^FF_Real)(b)^) // its parts can be different ones
	at :: proc(data: rawptr, offset: int) -> rawptr { return rawptr(uintptr(data) + uintptr(offset)) }
	list :: proc(a, b: rawptr, count: int, element: ^ff_runtime.Type_Info, depth: int) -> bool {
		for i in 0..<count do if !ff_same_data(at(a, i * element.size), at(b, i * element.size), element, depth) do return false
		return true
	}
	ff_step()
	if depth > 200 do ff_stop("")
	#partial switch v in ff_runtime.type_info_base(info).variant {
	case ^ff_runtime.Type_Info_Float:
		if info.size == 2 do return (^f16)(a)^ == (^f16)(b)^
		if info.size == 4 do return (^f32)(a)^ == (^f32)(b)^
		if info.size == 8 do return (^f64)(a)^ == (^f64)(b)^
	case ^ff_runtime.Type_Info_String: return (^cstring)(a)^ == (^cstring)(b)^ if v.is_cstring else (^string)(a)^ == (^string)(b)^
	case ^ff_runtime.Type_Info_Complex:
		if info.size == 4 do return (^complex32)(a)^ == (^complex32)(b)^
		if info.size == 8 do return (^complex64)(a)^ == (^complex64)(b)^
		if info.size == 16 do return (^complex128)(a)^ == (^complex128)(b)^
	case ^ff_runtime.Type_Info_Matrix:
		for j in 0..<v.column_count do if !list(at(a, j * v.elem_stride * v.elem_size), at(b, j * v.elem_stride * v.elem_size), v.row_count, v.elem, depth) do return false
		return true
	case ^ff_runtime.Type_Info_Array: return list(a, b, v.count, v.elem, depth)
	case ^ff_runtime.Type_Info_Enumerated_Array: return list(a, b, v.count, v.elem, depth)
	case ^ff_runtime.Type_Info_Slice:
		x, y := (^ff_runtime.Raw_Slice)(a)^, (^ff_runtime.Raw_Slice)(b)^
		return x.len == y.len && list(x.data, y.data, x.len, v.elem, depth)
	case ^ff_runtime.Type_Info_Dynamic_Array:
		x, y := (^ff_runtime.Raw_Slice)(a)^, (^ff_runtime.Raw_Slice)(b)^
		return x.len == y.len && list(x.data, y.data, x.len, v.elem, depth)
	case ^ff_runtime.Type_Info_Procedure: return (^rawptr)(a)^ == (^rawptr)(b)^
	case ^ff_runtime.Type_Info_Pointer:
		x, y := (^rawptr)(a)^, (^rawptr)(b)^
		return x == y || x != nil && y != nil && v.elem != nil && ff_same_data(x, y, v.elem, depth + 1)
	case ^ff_runtime.Type_Info_Map:
		x, y := any{a, info.id}, any{b, info.id}
		if ff_reflect.length(x) != ff_reflect.length(y) do return false
		at_x := 0
		search: for key, value in ff_reflect.iterate_map(x, &at_x) {
			at_y := 0
			for other, its_value in ff_reflect.iterate_map(y, &at_y) do if ff_same_data(key.data, other.data, v.key, depth) {
				if !ff_same_data(value.data, its_value.data, v.value, depth) do return false
				continue search
			}
			return false
		}
		return true
	case ^ff_runtime.Type_Info_Struct:
		for i in 0..<int(v.field_count) do if !ff_same_data(at(a, int(v.offsets[i])), at(b, int(v.offsets[i])), v.types[i], depth) do return false
		return true
	case ^ff_runtime.Type_Info_Union:
		x, y: i64
		ff_runtime.mem_copy(&x, at(a, int(v.tag_offset)), v.tag_type.size)
		ff_runtime.mem_copy(&y, at(b, int(v.tag_offset)), v.tag_type.size)
		if x != y do return false
		if x == 0 && !v.no_nil do return true
		return ff_same_data(a, b, v.variants[x if v.no_nil else x - 1], depth)
	}
	return ff_runtime.memory_equal(a, b, info.size)
}

// With everything behind it, for old(...)
ff_clone :: proc(value: $T) -> T {
	copied := value
	when ff_intrinsics.type_is_map(T) {
		copied = ff_runtime.make(T)
		for key, one in value do copied[key] = one
	} else when !ff_intrinsics.type_is_numeric(T) && !ff_intrinsics.type_is_boolean(T) && !ff_intrinsics.type_is_string(T) {
		seen: map[rawptr]rawptr
		ff_clone_data(&copied, ff_builtin.type_info_of(T), &seen)
	}
	return copied
}

ff_clone_data :: proc(data: rawptr, info: ^ff_runtime.Type_Info, seen: ^map[rawptr]rawptr) {
	at :: proc(data: rawptr, offset: int) -> rawptr { return rawptr(uintptr(data) + uintptr(offset)) }
	list :: proc(data: rawptr, count: int, element: ^ff_runtime.Type_Info, seen: ^map[rawptr]rawptr) -> rawptr {
		bytes, _ := ff_runtime.mem_alloc_bytes(ff_builtin.max(count * element.size, 1), ff_builtin.max(element.align, 1))
		ff_runtime.mem_copy(ff_builtin.raw_data(bytes), data, count * element.size)
		if !ff_is_flat(element) do for i in 0..<count do ff_clone_data(at(ff_builtin.raw_data(bytes), i * element.size), element, seen)
		return ff_builtin.raw_data(bytes)
	}
	#partial switch v in ff_runtime.type_info_base(info).variant {
	case ^ff_runtime.Type_Info_Array: if !ff_is_flat(v.elem) do for i in 0..<v.count do ff_clone_data(at(data, i * v.elem_size), v.elem, seen)
	case ^ff_runtime.Type_Info_Slice:
		x := (^ff_runtime.Raw_Slice)(data)
		x.data = list(x.data, x.len, v.elem, seen)
	case ^ff_runtime.Type_Info_Dynamic_Array:
		x := (^ff_runtime.Raw_Dynamic_Array)(data)
		x.data, x.cap = list(x.data, x.len, v.elem, seen), x.len
	case ^ff_runtime.Type_Info_Pointer:
		x := (^rawptr)(data)
		if x^ == nil || v.elem == nil do return
		if known, is_known := seen[x^]; is_known {
			x^ = known
			return
		}
		bytes, _ := ff_runtime.mem_alloc_bytes(ff_builtin.max(v.elem.size, 1), ff_builtin.max(v.elem.align, 1))
		ff_runtime.mem_copy(ff_builtin.raw_data(bytes), x^, v.elem.size)
		seen[x^] = ff_builtin.raw_data(bytes)
		x^ = ff_builtin.raw_data(bytes)
		ff_clone_data(x^, v.elem, seen)
	case ^ff_runtime.Type_Info_Struct: for i in 0..<int(v.field_count) do ff_clone_data(at(data, int(v.offsets[i])), v.types[i], seen)
	case ^ff_runtime.Type_Info_Union:
		x: i64
		ff_runtime.mem_copy(&x, at(data, int(v.tag_offset)), v.tag_type.size)
		if x != 0 || v.no_nil do ff_clone_data(data, v.variants[x if v.no_nil else x - 1], seen)
	}
}

// Of two slices, or of a slice and all that the other value has: nothing that the one has is an element of the other.
ff_is_disjoint :: proc(values: ..any) -> bool {
	Range :: struct { from, size: uintptr }
	collect :: proc(data: rawptr, info: ^ff_runtime.Type_Info, ranges: ^[dynamic]Range, depth := 0) {
		at :: proc(data: rawptr, offset: int) -> rawptr { return rawptr(uintptr(data) + uintptr(offset)) }
		#partial switch v in ff_runtime.type_info_base(info).variant {
		case ^ff_runtime.Type_Info_Array: if !ff_is_flat(v.elem) do for i in 0..<v.count do collect(at(data, i * v.elem_size), v.elem, ranges, depth)
		case ^ff_runtime.Type_Info_Slice, ^ff_runtime.Type_Info_Dynamic_Array:
			element: ^ff_runtime.Type_Info
			if slice, is_slice := v.(^ff_runtime.Type_Info_Slice); is_slice do element = slice.elem
			else do element = v.(^ff_runtime.Type_Info_Dynamic_Array).elem
			x := (^ff_runtime.Raw_Slice)(data)^ // both begin with the same two fields
			ff_runtime.append(ranges, Range{uintptr(x.data), uintptr(x.len * element.size)})
			if !ff_is_flat(element) do for i in 0..<x.len do collect(at(x.data, i * element.size), element, ranges, depth)
		case ^ff_runtime.Type_Info_Pointer: if x := (^rawptr)(data)^; x != nil && v.elem != nil && depth < 4 do collect(x, v.elem, ranges, depth + 1)
		case ^ff_runtime.Type_Info_Struct: for i in 0..<int(v.field_count) do collect(at(data, int(v.offsets[i])), v.types[i], ranges, depth)
		}
	}
	for value, i in values do for other in values[:i] {
		one, rest := value, other
		if _, is_slice := ff_runtime.type_info_base(ff_builtin.type_info_of(one.id)).variant.(^ff_runtime.Type_Info_Slice); !is_slice do one, rest = other, value
		its, all: [dynamic]Range
		collect(one.data, ff_builtin.type_info_of(one.id), &its)
		collect(rest.data, ff_builtin.type_info_of(rest.id), &all)
		if ff_builtin.len(its) == 0 || its[0].size == 0 do continue
		for range in all do if range.size > 0 && range.from < its[0].from + its[0].size && its[0].from < range.from + range.size do return false
	}
	return true
}

ff_is_flat :: proc(info: ^ff_runtime.Type_Info) -> bool {
	#partial switch _ in ff_runtime.type_info_base(info).variant {
	case ^ff_runtime.Type_Info_Integer, ^ff_runtime.Type_Info_Boolean, ^ff_runtime.Type_Info_Enum, ^ff_runtime.Type_Info_Rune, ^ff_runtime.Type_Info_Bit_Set, ^ff_runtime.Type_Info_Float: return true
	}
	return false
}

ff_at :: proc{ff_at_slice, ff_at_dynamic, ff_at_string, ff_at_array, ff_at_matrix, ff_at_map, ff_at_map_exactly, ff_at_pointer, ff_at_pointer_to_map, ff_at_pointer_to_array}
ff_at_slice :: proc(a: []$E, i: $N) -> (e: E) {
	if i >= 0 && i128(i) < i128(ff_builtin.len(a)) do return a[int(i)]
	ff_lose()
	return
}
ff_at_dynamic :: proc(a: [dynamic]$E, i: $N) -> E { return ff_at_slice(a[:], i) }
ff_at_pointer :: proc(a: ^[dynamic]$E, i: $N) -> E { return ff_at_slice(a[:], i) }
ff_at_string :: proc(a: string, i: $N) -> u8 { return ff_at_slice(transmute([]u8)a, i) }
ff_at_array :: proc(a: [$M]$E, i: $N) -> E { a := a; return ff_at_slice(a[:], i) }
ff_at_matrix :: proc(a: matrix[$R, $C]$E, j: $N) -> [R]E { a := a; if i128(j) < 0 || i128(j) >= i128(C) do ff_lose(); return a[int(j)] if i128(j) >= 0 && i128(j) < i128(C) else {} }
ff_at_pointer_to_array :: proc(a: ^[$M]$E, i: $N) -> E { return ff_at_slice(a[:], i) }
ff_at_map :: proc(a: map[$K]$V, key: K) -> V where !ff_intrinsics.type_is_integer(K) { return a[key] }
ff_at_map_exactly :: proc(a: map[$K]$V, key: $N) -> V where ff_intrinsics.type_is_integer(K), ff_intrinsics.type_is_integer(N) { return a[ff_element(K, key)] }
ff_at_pointer_to_map :: proc(a: ^map[$K]$V, key: K) -> V { return a[key] }

ff_list :: proc{ff_list_slice, ff_list_dynamic, ff_list_pointer, ff_list_array, ff_list_string, ff_list_map}
ff_list_slice :: proc(a: []$E) -> []E { return a }
ff_list_dynamic :: proc(a: [dynamic]$E) -> []E { return a[:] }
ff_list_pointer :: proc(a: ^[dynamic]$E) -> []E { return a[:] }
ff_list_array :: proc(a: [$M]$E) -> []E { copied := ff_runtime.new_clone(a); return copied[:] }
ff_list_map :: proc(a: map[$K]$V) -> []V { // only for sum(m), where the order is no matter
	values := ff_runtime.make([dynamic]V)
	for _, value in a do ff_runtime.append(&values, value)
	return values[:]
}
ff_list_string :: proc(a: string) -> []u8 { return transmute([]u8)a }

ff_part :: proc{ff_part_of_slice, ff_part_of_string, ff_part_of_dynamic}
ff_part_of_dynamic :: proc(a: [dynamic]$E, low, high: i128) -> []E { return ff_part_of_slice(a[:], low, high) }
ff_part_of_string :: proc(a: string, low, high: i128) -> string { return string(ff_part_of_slice(transmute([]u8)a, low, high)) }
ff_part_of_slice :: proc(a: []$E, low, high: i128) -> []E {
	return a[int(low):int(high)] if low >= 0 && low <= high && high <= i128(ff_builtin.len(a)) else nil
}

// {a, ..x} and {..x, ..y}
ff_with_first :: proc(first: $V, rest: $A/[]$E) -> A {
	all := ff_runtime.make(A, ff_builtin.len(rest) + 1)
	all[0] = ff_element(E, first)
	ff_runtime.copy(all[1:], rest)
	return all
}
ff_lasting :: proc(x: $A/[]$E) -> A {
	all := ff_runtime.make(A, ff_builtin.len(x))
	ff_runtime.copy(all, x)
	return all
}
ff_joined :: proc(x, y: $A/[]$E) -> A {
	all := ff_runtime.make(A, ff_builtin.len(x) + ff_builtin.len(y))
	ff_runtime.copy(all, x)
	ff_runtime.copy(all[ff_builtin.len(x):], y)
	return all
}
ff_nothing_of :: proc(x: $A/[]$E) -> A { return x[:0] }

ff_with_element :: proc{ff_with_element_in_slice, ff_with_element_in_dynamic, ff_with_element_in_array, ff_with_element_in_map, ff_with_element_in_map_exactly}
// Odin can't say what a []$E is if this is an argument of a call in a pred that calls itself, but it can for an $A.
ff_with_element_in_slice :: proc(a: $A/[]$E, i: $N, e: $V) -> A {
	copied := ff_runtime.make(A, ff_builtin.len(a))
	ff_runtime.copy(copied, a)
	if i >= 0 && i128(i) < i128(ff_builtin.len(a)) do copied[int(i)] = ff_element(E, e)
	else do ff_lose()
	return copied
}
ff_with_element_in_dynamic :: proc(a: [dynamic]$E, i: $N, e: $V) -> []E { return ff_with_element_in_slice(a[:], i, e) }
ff_with_element_in_array :: proc(a: [$M]$E, i: $N, e: $V) -> [M]E {
	copied := a
	if i >= 0 && i128(i) < M do copied[int(i)] = ff_element(E, e)
	else do ff_lose()
	return copied
}
// Odin doesn't find the right procedure of a group for 'a if x else b'.
ff_it :: #force_inline proc(a: $T) -> T { return a }

ff_element :: proc($E: typeid, e: $V) -> E {
	when E == FF_Real && V != FF_Real do return ff_real(e)
	else when ff_intrinsics.type_is_integer(E) && ff_intrinsics.type_is_integer(V) {
		if i128(E(e)) != i128(e) do ff_lose()
		return E(e)
	} else do return e
}
ff_with_element_in_map_exactly :: proc(a: map[$K]$V, key: $N, value: V) -> map[K]V where ff_intrinsics.type_is_integer(K), ff_intrinsics.type_is_integer(N) {
	copied := ff_clone(a)
	copied[ff_element(K, key)] = value
	return copied
}
ff_with_element_in_map :: proc(a: map[$K]$V, key: K, value: V) -> map[K]V where !ff_intrinsics.type_is_integer(K) {
	copied := ff_clone(a)
	copied[key] = value
	return copied
}

ff_behind :: proc{ff_behind_pointer, ff_behind_value}
ff_behind_pointer :: proc(p: ^$T) -> ^T {
	if p != nil do return p
	ff_lose()
	return ff_runtime.new(T)
}
ff_behind_value :: proc(value: $T) -> T where !ff_intrinsics.type_is_pointer(T) { return value }

ff_variant :: proc(value: $U, $T: typeid) -> T {
	inside, is_there := value.(T)
	if !is_there do ff_lose()
	return inside
}

// Only a clause has the exact ones.
ff_plus :: proc(a, b: i128) -> i128 { n, is_too_large := ff_intrinsics.overflow_add(a, b); if is_too_large do ff_lose(); return n }
ff_minus :: proc(a, b: i128) -> i128 { n, is_too_large := ff_intrinsics.overflow_sub(a, b); if is_too_large do ff_lose(); return n }
ff_times :: proc(a, b: i128) -> i128 { n, is_too_large := ff_intrinsics.overflow_mul(a, b); if is_too_large do ff_lose(); return n }

ff_not_zero :: proc(a: $T) -> T {
	when ff_intrinsics.type_is_float(T) do if ff.is_ieee do return a
	if a != 0 do return a
	ff_lose()
	return 1
}

ff_divisor :: proc(a: $T, line: int, divided: $U) -> T {
	when ff_intrinsics.type_is_integer(T) {
		is_too_large := false
		when T == U && !ff_intrinsics.type_is_unsigned(T) do is_too_large = a == -1 && divided == ff_builtin.min(T)
		if a == 0 || is_too_large {
			if ff.quiet > 0 do ff_lose()
			else do ff_stop("there is a division by zero" if a == 0 else "the smallest number is divided by -1", line)
			return 1
		}
	}
	return a
}

// a in the code, where a op b comes after it
ff_note :: #force_inline proc(op: rune, a, b: $T, id: int) {
	when ff_intrinsics.type_is_integer(T) && ff_builtin.size_of(T) <= 8 {
		if ff.quiet == 0 && (ff.overflow != 0 || ff.owner != ff.watched) || ff.quiet > 0 && !ff.is_in_input && ff.overflow_in_clause != 0 do return
		exact := i128(a) + i128(b) if op == '+' else i128(a) - i128(b) if op == '-' else i128(a) * i128(b)
		if i128(T(exact)) == exact do return
		text := ff_fmt.aprintf("%d %v %d is %d", a, op, b, T(exact)) if ff.is_told else ""
		if ff.quiet == 0 do ff.overflow, ff.overflow_text = id, text
		else if ff.is_in_input do ff.overflow_in_requires, ff.text_in_requires = id, text
		else do ff.overflow_in_clause, ff.text_in_clause = id, text
	}
}

// That there is enough memory is taken for granted. The last argument of a make can be an allocator instead of a length, and then nothing is looked at.
ff_length :: #force_inline proc(length: $T) -> T {
	when ff_intrinsics.type_is_integer(T) {
		if length < 0 do ff_stop("make received a negative length or capacity", ff.line)
		if u128(length) > 1 << 16 do ff_stop("")
	}
	return length
}

// Only the smallest number has no opposite.
ff_member :: proc(n: $T, line: int, $E: typeid) -> E {
	for member in E do if i128(member) == i128(n) do return member
	if ff.quiet > 0 do ff_lose()
	else do ff_stop("there is no member with this number", line)
	return E(n)
}

ff_clamp :: proc(value, low, high: $T, line: int) -> T {
	if low > high do if ff.quiet > 0 do ff_lose()
	else do ff_stop("the lower limit of clamp is above the upper one", line)
	return ff_builtin.clamp(value, low, high)
}

ff_abs :: proc(a: $T, id: int) -> T { ff_note_smallest("abs(%d) is %d", a, id); return ff_builtin.abs(a) }
ff_opposite :: proc(a: $T, id: int) -> T { ff_note_smallest("-(%d) is %d", a, id); return -a }
ff_note_smallest :: proc(text: string, a: $T, id: int) {
	when ff_intrinsics.type_is_integer(T) do if a < 0 && a == -a && ff.quiet == 0 && ff.overflow == 0 && ff.owner == ff.watched {
		ff.overflow, ff.overflow_text = id, ff_fmt.aprintf(text, a, a) if ff.is_told else ""
	}
}

ff_add :: proc(a, b: $T, id: int) -> T where ff_builtin.size_of(T) > 0 {
	when ff_intrinsics.type_is_string(T) do return ff_strings.concatenate({a, b})
	else {
		ff_note('+', a, b, id)
		return a + b
	}
}
ff_sub :: proc(a, b: $T, id: int) -> T where ff_builtin.size_of(T) > 0 { ff_note('-', a, b, id); return a - b }
ff_mul :: proc(a, b: $T, id: int) -> T where ff_builtin.size_of(T) > 0 { ff_note('*', a, b, id); return a * b }

// In a clause they can have different types.
ff_add_any :: proc{ff_add, ff_add_mixed}
ff_sub_any :: proc{ff_sub, ff_sub_mixed}
ff_mul_any :: proc{ff_mul, ff_mul_mixed}
ff_add_mixed :: proc(a: $A, b: $B, id: int) -> i128 where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return ff_sum_mixed(a, b) }
ff_sub_mixed :: proc(a: $A, b: $B, id: int) -> i128 where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return ff_difference_mixed(a, b) }
ff_mul_mixed :: proc(a: $A, b: $B, id: int) -> i128 where A != B, ff_intrinsics.type_is_integer(A), ff_intrinsics.type_is_integer(B) { return ff_product_mixed(a, b) }

ff_exactly :: proc{ff_exactly_number, ff_exactly_other}
ff_exactly_number :: proc(a: $T) -> i128 where ff_intrinsics.type_is_integer(T) { return i128(a) }
ff_exactly_other :: proc(a: $T) -> T where !ff_intrinsics.type_is_integer(T) { return a }

// 'forall x in a' is about the elements of a slice and about the keys of a map.
ff_keys :: proc{ff_keys_of_map, ff_list_slice, ff_list_dynamic, ff_list_pointer, ff_list_array}
ff_keys_of_map :: proc(a: map[$K]$V) -> []K {
	keys := ff_runtime.make([dynamic]K)
	for key in a do ff_runtime.append(&keys, key)
	return keys[:]
}

// What 'for x in a' can be written as with an index. For a string it can't.
ff_elements :: proc{ff_list_slice, ff_list_dynamic, ff_list_array, ff_string_elements, ff_entries, ff_entries_behind}

// A map in the order of this loop, which is another one each time.
FF_Entries :: struct($K, $V: typeid) { keys: []K, whole: map[K]V }
ff_entries :: proc(a: map[$K]$V) -> FF_Entries(K, V) { return {ff_keys_of_map(a), a} }
ff_entries_behind :: proc(a: ^map[$K]$V) -> FF_Entries(K, V) { return ff_entries(a^) }
ff_seen :: proc(a: FF_Entries($K, $V), rounds: int) -> map[K]V {
	part := ff_runtime.make(map[K]V)
	for key in a.keys[:rounds] do part[key] = a.whole[key]
	return part
}

ff_how_many :: proc{ff_how_many_elements, ff_how_many_entries}
ff_how_many_elements :: proc(a: $A) -> int where !ff_intrinsics.type_is_struct(A) { return ff_builtin.len(a) }
ff_how_many_entries :: proc(a: FF_Entries($K, $V)) -> int { return ff_builtin.len(a.keys) }

ff_second :: proc{ff_second_index, ff_second_value}
ff_second_index :: proc(a: $A, i: int) -> int where !ff_intrinsics.type_is_struct(A) { return i }
ff_second_value :: proc(a: FF_Entries($K, $V), i: int) -> (value: V) { if i < ff_builtin.len(a.keys) do value = a.whole[a.keys[i]]; return }

ff_string_elements :: proc(a: string) -> string { return a }

// Range loops over strings yield runes and advance the index in bytes.
// The invariant is checked again at len(a), including for an empty string.
ff_advance :: proc(a: $A, i: int) -> int {
	when A == string {
		_, width := ff_utf8.decode_rune(a[i:])
		return i + width
	} else do return i + 1
}
ff_current :: proc{ff_current_element, ff_current_rune, ff_current_key}
ff_current_key :: proc(a: FF_Entries($K, $V), i: int) -> K { return a.keys[i] }
ff_current_element :: proc(a: []$E, i: int) -> E { return a[i] }
ff_current_rune :: proc(a: string, i: int) -> rune {
	c, _ := ff_utf8.decode_rune(a[i:])
	return c
}

ff_count :: proc(x: []$E, e: E, from, to: $N) -> (n: i128) {
	for i in ff_builtin.max(i128(from), 0)..<ff_builtin.min(i128(to), i128(ff_builtin.len(x))) do n += i128(ff_same(x[i], e))
	return
}

ff_is_permutation :: proc{ff_is_permutation_of_all, ff_is_permutation_between}
ff_is_permutation_of_all :: proc(x, y: []$E) -> bool { return ff_is_permutation_between(x, y, 0, ff_builtin.len(x)) }
ff_is_permutation_between :: proc(x, y: []$E, from, to: int) -> bool {
	if ff_builtin.len(x) != ff_builtin.len(y) do return false
	for one, i in x {
		if i < from || i >= to {
			if !ff_same(one, y[i]) do return false
		} else if ff_count(x, one, from, to) != ff_count(y, one, from, to) do return false
	}
	return true
}

ff_is_swapped :: proc(x, y: []$E, i, j: int) -> bool {
	if ff_builtin.len(x) != ff_builtin.len(y) do return false
	if i < 0 || j < 0 || i >= ff_builtin.len(x) || j >= ff_builtin.len(x) {
		ff_lose()
		return false
	}
	for one, k in x do if !ff_same(one, y[j if k == i else i if k == j else k]) do return false
	return true
}

// What is broken ---------------------------------------------------------------------------------------------------------------

ff_begin_clause :: #force_inline proc() -> bool {
	if ff.quiet > 0 || ff.broken != 0 do return false
	ff.quiet, ff.is_lost, ff.overflow_in_clause = 1, false, 0
	return true
}

ff_end_clause :: proc(holds: bool, id: int, by_caller := false, round := -1, names: []string = nil, values: ..any) {
	ff.quiet = 0
	ff_step()
	ff.is_lost ||= !holds && ff_has_no_number()
	if ff.is_lost do ff.lost[id] += 1
	if ff.is_lost do return
	ff.seen[id] += 1
	if holds do return
	if ff.owner != ff.watched do return
	if ff.known[id] {
		if by_caller do ff_stop("")
		return
	}
	ff.broken, ff.round = id, round
	if by_caller do ff.stopped_line = ff.line
	if ff.is_told do ff.detail = ff_named(names, values)
	ff_stop("")
}

ff_guess :: proc(holds: bool, id: int) {
	ff.quiet = 0
	ff.seen[id] += 1
	if ff.is_lost || !holds && !ff_has_no_number() do ff.wrong[id] = true
}

// The numbers of a loop at the beginning of a round. 1prover looks for equations between them.
FF_SAMPLES :: 400
FF_NUMBERS :: 8
FF_Samples :: struct {
	count: int,
	rows: [FF_SAMPLES][FF_NUMBERS]i64,
}
ff_samples: [16]FF_Samples // for the first loops. What is made in a run is gone after it

ff_sample :: proc(loop: int, values: [FF_NUMBERS]i64) {
	if ff.owner != ff.watched || ff.quiet > 0 do return
	all := &ff_samples[loop]
	for value in values do if ff_builtin.abs(value) > 1 << 20 do return
	if all.count == FF_SAMPLES do return
	for row in all.rows[:all.count] do if row == values do return
	all.rows[all.count] = values
	all.count += 1
}

@(export)
ff_samples_of :: proc "contextless" (loop: int) -> ^FF_Samples { return &ff_samples[loop] }

@(export)
ff_is_wrong :: proc "c" (id: int) -> bool { return ff.wrong[id] }

ff_put :: proc(b: ^[dynamic]u8, parts: ..string) { for part in parts do ff_runtime.append(b, part) }

ff_named :: proc(names: []string, values: []any) -> string {
	b := ff_runtime.make([dynamic]u8)
	for name, i in names {
		if i > 0 do ff_runtime.append(&b, ", ")
		ff_put(&b, name, " = ")
		ff_write(&b, values[i])
	}
	return string(b[:])
}

ff_told_input :: proc(names: []string, values: ..any) { if ff.is_told do ff.input = ff_named(names, values) }

ff_told_result :: proc(values: ..any) {
	if !ff.is_told || ff.quiet > 0 do return
	b := ff_runtime.make([dynamic]u8)
	for value, i in values {
		if i > 0 do ff_runtime.append(&b, ", ")
		ff_write(&b, value)
	}
	ff.result = string(b[:])
}

ff_write :: proc(b: ^[dynamic]u8, value: any, depth := 0) {
	if ff_builtin.len(b) > 1500 do return
	if number, is_real := value.(FF_Real); is_real {
		ff_write(b, ff_about(number), depth)
		return
	}
	if z, is_complex := value.(FF_Complex); is_complex {
		ff_write(b, ff_builtin.complex(ff_about(z.re), ff_about(z.im)), depth)
		return
	}
	list :: proc(b: ^[dynamic]u8, data: rawptr, count: int, element: ^ff_runtime.Type_Info, depth: int) {
		ff_runtime.append(b, "[")
		for i in 0..<count {
			if i > 0 do ff_runtime.append(b, ", ")
			if i >= 8 && count > 20 {
				rest := ff_fmt.aprintf("... %d in all", count)
				ff_runtime.append(b, rest)
				break
			}
			ff_write(b, any{rawptr(uintptr(data) + uintptr(i * element.size)), element.id}, depth)
		}
		ff_runtime.append(b, "]")
	}
	if info := ff_builtin.type_info_of(value.id); ff_is_box(info) {
		ff_write(b, any{(^rawptr)(value.data)^, ff_inside_box(info).id}, depth)
		return
	}
	#partial switch v in ff_runtime.type_info_base(ff_builtin.type_info_of(value.id)).variant {
	case ^ff_runtime.Type_Info_Pointer:
		pointer := (^rawptr)(value.data)^
		if pointer == nil || v.elem == nil do ff_runtime.append(b, "nil")
		else if depth > 8 do ff_runtime.append(b, "...")
		else {
			#partial switch _ in ff_runtime.type_info_base(v.elem).variant {
			case ^ff_runtime.Type_Info_Struct, ^ff_runtime.Type_Info_Union, ^ff_runtime.Type_Info_Integer: ff_runtime.append(b, "&")
			}
			ff_write(b, any{pointer, v.elem.id}, depth + 1)
		}
	case ^ff_runtime.Type_Info_Procedure:
		called := "nil" if (^rawptr)(value.data)^ == nil else "a procedure"
		for i := 0; called == "a procedure"; i += 1 {
			id, its_value, name, _ := ff_procedure(i)
			if id == nil do break
			if its_value == (^rawptr)(value.data)^ do called = name
		}
		ff_runtime.append(b, called)
	case ^ff_runtime.Type_Info_Struct:
		ff_runtime.append(b, "{")
		for i in 0..<int(v.field_count) {
			if i > 0 do ff_runtime.append(b, ", ")
			ff_put(b, v.names[i], " = ")
			ff_write(b, any{rawptr(uintptr(value.data) + v.offsets[i]), v.types[i].id}, depth)
		}
		ff_runtime.append(b, "}")
	case ^ff_runtime.Type_Info_Union:
		tag: i64
		ff_runtime.mem_copy(&tag, rawptr(uintptr(value.data) + v.tag_offset), v.tag_type.size)
		if tag == 0 && !v.no_nil do ff_runtime.append(b, "nil")
		else {
			variant := v.variants[tag if v.no_nil else tag - 1]
			if named, is_named := variant.variant.(^ff_runtime.Type_Info_Named); is_named do ff_runtime.append(b, named.name)
			ff_write(b, any{value.data, variant.id}, depth)
		}
	case ^ff_runtime.Type_Info_Slice:
		x := (^ff_runtime.Raw_Slice)(value.data)
		list(b, x.data, x.len, v.elem, depth)
	case ^ff_runtime.Type_Info_Dynamic_Array:
		x := (^ff_runtime.Raw_Slice)(value.data)
		list(b, x.data, x.len, v.elem, depth)
	case ^ff_runtime.Type_Info_Array: list(b, value.data, v.count, v.elem, depth)
	case ^ff_runtime.Type_Info_String: ff_runtime.append(b, "nil" if v.is_cstring && (^rawptr)(value.data)^ == nil else ff_fmt.aprintf("%q", value))
	case ^ff_runtime.Type_Info_Enum:
		ff_runtime.append(b, ".")
		ff_runtime.append(b, ff_fmt.aprint(value))
	case: ff_runtime.append(b, ff_fmt.aprint(value))
	}
}

// The runs ---------------------------------------------------------------------------------------------------------------------

ff_enter :: proc() {
	ff_step()
	ff.depth += 1
	if ff.depth > FF_MOST_DEPTH do ff_end_endless()
}

FF_Key :: struct { broken, line: int, stopped: string }

// With no choices they are made at random. What a clause says about a call is only looked at once, as long as it isn't known to be broken.
ff_once :: proc(test: proc() -> bool, watched: int, is_told: bool) -> (next: FF_Next, key: FF_Key) {
	ff_runtime.free_all(ff_virtual.arena_allocator(&ff.arena))
	ff_runtime.clear(&ff.numbers)
	ff_runtime.clear(&ff.floats)
	ff_runtime.clear(&ff.lengths)
	ff_forget_floats()
	ff.at, ff.watched, ff.owner, ff.depth, ff.quiet, ff.steps = 0, watched, 0, 0, 0, 0
	ff.is_lost, ff.is_told, ff.broken, ff.overflow, ff.overflow_in_requires, ff.overflow_in_clause, ff.stopped, ff.stopped_line, ff.line = false, is_told, 0, 0, 0, 0, "", 0, 0
	ff.began = ff_used()
	ff.input, ff.detail, ff.result, ff.overflow_text, ff.stopped_file = "", "", "", "", ""
	context.allocator = ff_virtual.arena_allocator(&ff.arena)
	context.temp_allocator = context.allocator
	context.assertion_failure_proc = ff_failed
	ff.run_context = context
	if ff_libc.setjmp(&ff.back) == 0 {
		next = .Done if test() else .Rejected
		return next, {}
	}
	if ff.broken == 0 && ff.stopped == "" || ff.is_in_input do return .Rejected, {}
	// "-1 is out of range 0..<5" is the same mistake as "... 0..<2"
	kind := ff.stopped if ff.broken == 0 else ""
	for c, i in kind do if c >= '0' && c <= '9' || c == '-' {
		kind = kind[:i]
		break
	}
	return .Stopped, {ff.broken, ff.stopped_line, kind}
}

ff_is_pure :: proc(f: $T) -> bool {
	for i := 0;; i += 1 {
		id, value, _, is_pure := ff_procedure(i)
		if id == nil do return true
		if value == rawptr(f) do return is_pure
	}
}

// FF-ONLY-HERE: the library has the real ones of these.
FF_CLAUSES :: 1
ff_tests := []proc() -> bool{}
ff_letters := []rune{}
ff_texts := []string{}
ff_procedure :: proc(i: int) -> (id: typeid, value: rawptr, name: string, is_pure: bool) { return }
// FF-END

ff_kept :: proc(text: string) -> string { return ff_fmt.aprintf("%s", text, allocator = ff_runtime.heap_allocator()) }

@(export)
ff_times_seen :: proc "c" (id: int) -> int { return ff.seen[id] }

@(export)
ff_times_lost :: proc "c" (id: int) -> int { return ff.lost[id] }

// Milliseconds of the processor, or a computer that is busy would find less.
ff_used :: proc() -> int { return int(ff_libc.clock()) * 1000 / int(ff_libc.CLOCKS_PER_SEC) }

@(export)
ff_explore :: proc "c" (watched: int, milliseconds: int, seed: u64, is_ieee: bool, constants, given: []i128, floats: []f64, reports: []FF_Broken_Report) -> (found: int) {
	context = ff_runtime.default_context()
	handler :: proc "c" (signal: i32) {
		context = ff_runtime.default_context()
		ff_libc.signal(signal, handler)
		ff_stop("a pointer is nil", ff.line)
	}
	ff_libc.signal(ff_libc.SIGSEGV, handler)
	ff_libc.signal(10, handler)
	test := ff_tests[watched]
	ff.is_ieee = is_ieee
	ff.wrong, ff.known, ff.seen, ff.lost = ff_runtime.make([]bool, FF_CLAUSES), ff_runtime.make([]bool, FF_CLAUSES), ff_runtime.make([]int, FF_CLAUSES), ff_runtime.make([]int, FF_CLAUSES)
	ff.choices, ff.numbers, ff.floats, ff.lengths = ff_runtime.make([dynamic]u64), ff_runtime.make([dynamic]i128), ff_runtime.make([dynamic]f64), ff_runtime.make([dynamic]int)
	ff.random, ff.constants, ff.given, ff.float_constants = seed * 0x9E3779B97F4A7C15 + 1, constants, given, floats
	accepted: [dynamic][]u64
	ff.most_steps = FF_MOST_STEPS
	runs, rejected, unsure := 0, 0, 0
	start := ff_used()
	for found < ff_builtin.len(reports) && runs < FF_MOST_RUNS && ff_used() - start < milliseconds {
		ff_runtime.clear(&ff.choices)
		ff.is_repeated = false
		if ff_builtin.len(accepted) > 0 && runs % 2 == 1 {
			ff.at = 0
			seedling := accepted[(ff.random >> 9) % u64(ff_builtin.len(accepted))]
			ff_runtime.append(&ff.choices, ..seedling)
			for _ in 0..=(ff.random >> 20) % 3 {
				ff.random = ff.random * 6364136223846793005 + 1442695040888963407
				if ff_builtin.len(ff.choices) > 0 do ff.choices[(ff.random >> 33) % u64(ff_builtin.len(ff.choices))] = (ff.random >> 12) % 64
			}
		}
		next, key := ff_once(test, watched, false)
		if next == .Rejected {
			rejected += 1
			if ff.is_lost do unsure += 1
			continue
		}
		runs += 1
		if ff_builtin.len(accepted) < 200 {
			kept := ff_runtime.make([]u64, ff.at)
			ff_runtime.copy(kept, ff.choices[:ff.at])
			ff_runtime.append(&accepted, kept)
		}
		if next != .Stopped do continue
		if key.stopped == FF_ENDLESS do ff.most_steps = FF_STEPS_IF_ENDLESS
		is_known := false
		for report in reports[:found] do is_known ||= key.broken == report.broken && (key.broken != 0 || key.line == report.stopped_line && ff_strings.has_prefix(report.stopped, key.stopped))
		if is_known do continue
		key.stopped = ff_kept(key.stopped)
		ff_shrink(test, watched, key)
		defer if key.broken != 0 do ff.known[key.broken] = true
		again, other := ff_once(test, watched, true)
		is_same := again == .Stopped && other == key
		// Only what happens again with the same input is shown. If a run only took too long this time, then nobody knows.
		if !is_same do continue
		reports[found] = {broken = key.broken, stopped_line = key.line, round = ff.round, overflow = ff.overflow, size = ff.at, stopped = ff_kept(ff.stopped), stopped_file = ff_kept(ff.stopped_file), input = ff_kept(ff.input), detail = ff_kept(ff.detail), result = ff_kept(ff.result), overflow_text = ff_kept(ff.overflow_text)}
		if key.broken != 0 && ff.overflow_in_clause != 0 {
			reports[found].overflow, reports[found].overflow_in, reports[found].overflow_text = ff.overflow_in_clause, .Clause, ff_kept(ff.text_in_clause)
		} else if ff.overflow == 0 && ff.overflow_in_requires != 0 {
			reports[found].overflow, reports[found].overflow_in, reports[found].overflow_text = ff.overflow_in_requires, .Requires, ff_kept(ff.text_in_requires)
		}
		found += 1
	}
	for &report in reports[:ff_builtin.max(found, 1)] do report.runs, report.rejected, report.unsure = runs, rejected, unsure
	return
}

ff_shrink :: proc(test: proc() -> bool, watched: int, key: FF_Key) {
	ff.is_repeated = true
	best := ff_runtime.make([dynamic]u64)
	ff_runtime.append(&best, ..ff.choices[:ff.at])
	try :: proc(test: proc() -> bool, watched: int, key: FF_Key, best: ^[dynamic]u64, tries: ^int) -> bool {
		tries^ += 1
		length := ff_builtin.len(ff.choices)
		next, other := ff_once(test, watched, false)
		if next != .Stopped || other != key do return false
		ff_runtime.clear(best)
		ff_runtime.append(best, ..ff.choices[:ff_builtin.min(ff.at, length)])
		return true
	}
	is_late :: proc(began: int) -> bool { return ff_used() - began > 300 }
	slice_of :: proc(a: []int) -> []int { copied := ff_runtime.make([]int, ff_builtin.len(a), ff_runtime.heap_allocator()); ff_runtime.copy(copied, a); return copied }
	set :: proc(parts: ..[]u64) {
		ff_runtime.clear(&ff.choices)
		for part in parts do ff_runtime.append(&ff.choices, ..part)
	}
	tries := 0
	began := ff_used()
	for is_better := true; is_better && tries < 4000 && !is_late(began); {
		is_better = false
		for size := 8; size > 0; size /= 2 do for i := ff_builtin.len(best) - size; i >= 0; i -= 1 {
			if i + size > ff_builtin.len(best) || is_late(began) do continue
			set(best[:i], best[i+size:])
			if try(test, watched, key, &best, &tries) do is_better = true
		}
		for i := 0; i < ff_builtin.len(best); i += 1 do for smaller in ([4]u64{0, 1, best[i] / 2, best[i] - ff_builtin.min(best[i], 1)}) {
			if i >= ff_builtin.len(best) || smaller >= best[i] || is_late(began) do continue
			set(best[:])
			ff.choices[i] = smaller
			if try(test, watched, key, &best, &tries) do is_better = true
		}
		// The largest int isn't one choice but two or three, so the small numbers are tried in its place: 0 says that it is one, and then which.
		numbers: for i := 0; i < ff_builtin.len(best); i += 1 do if best[i] > 8 do for n in 1..=u64(7) do for rest in i + 2..=i + 3 {
			set(best[:i], {0, n}, best[ff_builtin.min(rest, ff_builtin.len(best)):])
			if is_late(began) || !try(test, watched, key, &best, &tries) do continue
			is_better = true
			continue numbers
		}
		// One element less, with everything that was chosen for it
		set(best[:])
		ff_once(test, watched, false)
		for at in slice_of(ff.lengths[:]) do for size in 1..=8 do if at + 2 + size <= ff_builtin.len(best) && best[at] > 0 && !is_late(began) {
			set(best[:at], {best[at] - 1}, best[at+1:at+2], best[at+2+size:])
			if try(test, watched, key, &best, &tries) do is_better = true
		}
	}
	// If a slice with an element breaks it too, then that says more than an empty one.
	set(best[:])
	ff_once(test, watched, false)
	#reverse for at in slice_of(ff.lengths[:]) do if at >= ff_builtin.len(best) || best[at] == 0 {
		for ff_builtin.len(best) < at + 2 do ff_runtime.append(&best, 0)
		set(best[:at], {1}, best[at+1:at+2], {0, 1}, best[at+2:])
		try(test, watched, key, &best, &tries)
	}
	set(best[:])
}
