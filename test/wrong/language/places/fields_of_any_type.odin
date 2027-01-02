package places

A_Kind :: struct { name: string, params: []^A_Kind, run: proc(x: ^A_Kind) -> ^A_Kind }

A_Value :: struct { type: ^A_Kind, ast: rawptr }

A_Binding :: struct { name: string, value: A_Value, old: map[int]int }

// @Verif ensures result == -1
lookup_wrong :: proc(env: []A_Binding, name: string) -> int {
	#reverse for binding, i in env do if binding.name == name do return i
	return -1
}
