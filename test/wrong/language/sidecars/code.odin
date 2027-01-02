package sidecars

Kind :: enum { A, B }

same :: proc(x, y: Kind) -> bool { return x == y }

main :: proc() { assert(!same(.A, .B)) }
