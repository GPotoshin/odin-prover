package printing
import "core:fmt"

// @Verif ensures result == a + 1
next_wrong :: proc(a: int) -> int { fmt.println("here", a); fmt.eprintln("there"); return a + 2 }

// @Verif requires n in 0..<100
// @Verif ensures result == n
count_wrong :: proc(n: int) -> (result: int) {
	for i in 0..<n { fmt.print(i); result += 1; if i == 50 { result += 1 } }
	return
}

main :: proc() { assert(next_wrong(1) == 3 && count_wrong(3) == 3) }
