package places

A_Kind :: struct { name: string, params: []^A_Kind, run: proc(x: ^A_Kind) -> ^A_Kind }

A_Value :: struct { type: ^A_Kind, ast: rawptr }

A_Binding :: struct { name: string, value: A_Value, old: map[int]int }

// @Verif ensures result == -1 || 0 <= result && result < len(env) && env[result].name == name
// @Verif ensures forall i in result + 1..<len(env) :: env[i].name != name
lookup_position :: proc(env: []A_Binding, name: string) -> int {
	#reverse for binding, i in env do if binding.name == name do return i
	return -1
}

// @Verif ensures result == (b.name == "x")
is_x :: proc(b: A_Binding) -> bool { return b.name == "x" }
