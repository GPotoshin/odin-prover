package printing
import "core:fmt"

// What is printed doesn't change a proof, and a run that looks for a mistake prints to nowhere.

// @Verif ensures result == a + 1
next :: proc(a: int) -> int { fmt.printf("%d\n", a); return a + 1 }

// @Verif requires n in 0..<100
// @Verif ensures result == n
count :: proc(n: int) -> (result: int) {
	for i in 0..<n { fmt.print(i, ""); result += 1 }
	return
}

main :: proc() { assert(next(1) == 2 && count(3) == 3) }
