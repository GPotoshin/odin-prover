#!/usr/bin/env python3
"""What 1prover does with paths, flags, its cache and definitions that it can't read. Each case says which exit code and which words have to come out.

    python3 checks/check_command_line.py [path-to-1prover]
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BINARY = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "1prover").resolve()

FILES = {
    "good/a.odin": """package good
// @Verif requires n < max(int) ensures result == n + 1
next :: proc(n: int) -> int { return n + 1 }
""",
    "bad/a.odin": """package bad
// @Verif ensures result > n
same :: proc(n: int) -> int { return n }

// @Verif ensures result == n
right :: proc(n: int) -> int { return n }
""",
    "clause/a.odin": """package clause
// @Verif requires n in 0..<20 ensures result == n
count :: proc(n: int) -> int {
	x := 0
	// @Verif invariant x == 0
	for x < n do x += 1
	return x
}
""",
    "conditions/a.odin": """package conditions
// @Verif ensures result == x
echo :: proc(x: f64) -> f64 { return x }

// @Verif trusted ensures result == 42
fake :: proc() -> int { return 0 }

// @Verif ensures result == 42
caller :: proc() -> int { return fake() }
""",
    "syntax/a.odin": "package syntax\n\nf :: proc() -> int { return ( }\n",
    "lost/a.odin": "package lost\n\n// @Verif ensures 1 == 2\nLIMIT :: 3\n",
    "lonely/a.1prover": "package nobody\n\n@(verify = \"b.odin\")\nf :: contract { ensures true }\n",
    "ask/a.odin": """package ask
// @Verif requires n >= 0 && n < 100 ensures result >= 0
total :: proc(n: int) -> int {
	sum := 0
	for i in 0..<n {
		sum += 1
	}
	assert(n < 100)
	return sum
}
""",
    "blocked/a.odin": """package blocked
// @Verif requires n >= 0 ensures result >= 0
f :: proc(n: int) -> int {
	assert(n < 50)
	return n
}
""",
    "callbacks/a.odin": """package callbacks
// @Verif ensures result == 1
call :: proc(f: proc(x: int) -> int) -> int { _ = f(1); return 1 }

// @Verif requires f != nil && is_pure(f) ensures result == 1
call_pure :: proc(f: proc(x: int) -> int) -> int { _ = f(1); return 1 }
""",
    "given/a.odin": """package given
bump :: proc(a: []int) -> int { if len(a) > 0 do a[0] += 1; return 0 }
stops :: proc(a: []int) -> int { panic("no") }

// @Verif requires f != nil && len(a) > 0 ensures result == old(a[0])
first_after :: proc(f: proc(a: []int) -> int, a: []int) -> int { _ = f(a); return a[0] }

// @Verif requires f != nil ensures result == 1
quiet :: proc(f: proc(a: []int) -> int, a: []int) -> int { _ = f(a); return 1 }
""",
    "with_code/a.odin": """package with_code
next :: proc(x: int) -> int { return x }
""",
    "with_code/a.1prover": """package with_code

@(verify = "a.odin")
next :: contract { ensures result == x }

twice :: proc(x: int) -> int { return next(next(x)) }
""",
    "hints/a.odin": """package hints
same_line :: proc(n: int) -> int {
	x, y := 0, 1
	for i in 0..<n { x += 1 }; for j in 0..<x { y = (y * 3) % 7 }
	return y
}
""",
    "hints/a.1prover": """package hints

@(verify = "a.odin")
same_line :: contract {
	requires 0 <= n && n <= 100
	ensures result > 0
}
""",
    "opposite/a.1prover": """package opposite
Point :: struct { x, y: Real }
Loose :: struct { x, y: f64 }
@(abstract) some :: func(n: int) -> Real
built :: lemma(p: Point, x: Real) { requires p.x == x ensures Point{x, p.y} == p }
halved :: lemma(x: Real) { ensures x * (1/2) == x / 2 }
unknown_wrong :: lemma() { ensures some(1) == some(1) + 1 }
unknown_too :: lemma() { ensures some(1) == some(2) }
loose :: lemma(p: Loose, x: f64) { requires p.x == x ensures Loose{x, p.y} == p }
""",
    "outside/a.odin": "package outside\n\nis_small :: pred(a: int) { a < 3 }\n\n// @Verif ensures result == 1\none :: proc() -> int { return 1 }\n",
    "links/a.odin": """package links
Node :: struct { value: int, next: ^Node }

// @Verif requires n != nil && n.next != nil ensures n.next.value == 3
behind :: proc(n: ^Node) { n.next.value = 3 }
""",
    "opposite_axiom/a.1prover": """package opposite_axiom
@(abstract) some :: func(n: int) -> int
impossible :: axiom(n: int) { ensures some(n) > some(n) + 1 }
by_axiom :: lemma() { ensures some(1) == some(2) }
""",
    "sidecar/a.odin": """package sidecar
emit :: proc(x: int) -> int { a := []int{1}; return a[x] }
table := [?]proc(x: int) -> int{emit}
// @Verif ensures result == 2
two_wrong :: proc() -> int { return 1 }
run :: proc(x: int) -> int { f := emit; return f(x) }
next :: proc(x: int) -> int {
	add :: proc(x: int) -> int { return x + 1 }
	return add(x)
}
""",
    "sidecar/one.1prover": "package sidecar\n\n@(verify = \"a.odin\")\nnext.add :: contract { requires x < 9 ensures result == x + 1 }\n\n@(verify = \"a.odin\")\nnext :: contract { requires x < 9 ensures result == x + 1 }\n",
    "dots/a.odin": "package dots\n\nnext :: proc(x: int) -> int {\n\tadd :: proc(x: int) -> int { return x }\n\treturn add(x)\n}\n",
    "dots/a.1prover": "package dots\n\n@(verify = \"a.odin\")\nnext. :: contract { ensures true }\n\n@(verify = \"a.odin\")\nadd :: contract { ensures true }\n",
    "empty/readme.txt": "nothing\n",
    "returns/a.odin": "package returns\n\n// @Verif ensures result == 4\nseven :: proc() -> int { return 3 }\n\n// @Verif ensures result == \"ho\"\ngreeting :: proc() -> string { return \"hi\" }\n",
    "older/a.odin": "package older\n\n// @Verif h :: pred(n: Nat) -> Nat { n + 1 }\n\n// @Verif ensures result == h(1)\ntwo :: proc() -> int { return 2 }\n",
    "exact/a.odin": """package exact
// @Verif ensures #Real(result == 0.1)
tenth_wrong :: proc() -> f64 { return 0.1 }

// @Verif ensures result == 0.1
tenth :: proc() -> f64 { return 0.1 }

// @Verif ensures #Real (x >= 0) ==> result == x + 1
spaced :: proc(x: f64) -> f64 { return x + 1 }

// @Verif requires #Real abs(x) <= 1e10 ensures #Real(x >= 0) ==> result >= 1
whole :: proc(x: f64) -> f64 { return x + 1 }

/* @Verif @Real
requires abs(x) <= 100
ensures result == x + 0.1
*/
block_wrong :: proc(x: f64) -> f64 { return x + 0.1 }
""",
}

# A definition that can't be read, and what has to be in the message
DEFINITIONS = {
    "g :: func(n: Nat) -> Nat": "@(abstract)",
    "k :: lemma(n: Nat) { n >= 0 }": "ensures",
    "@(abstract)\nk :: func(n: Nat) -> Nat { n }": "abstract",
    "k :: func(n: Nat) -> bool { n > 3 }": "pred",
    "k :: func(n: Nat) { n > 3 }": "pred",
    "k :: lemma(n: Nat) { ensures forall i, j in 0..<n :: i == j }": "'i in 0..<n, j in 0..<n', got",
    "k :: lemma(a: u8, z: Zahl) { requires z == 256 ensures a + 1 <= z }": "Zahl(",
    "k :: pred(a, b) { a == b }": "'a' has no type in the pred 'k'",
    "k :: pred(a: int) { exists b :: b > a }": "'b' has no type",
    "k :: pred(a: int) { a > 0 }\nk :: pred(a: bool) { a }": "k :: pred{",
    "k :: pred(a: int) { a > 0 }\nn :: pred{k, kk}": "there is no 'kk' for the group 'n', did you mean 'k'?",
    "k :: pred(a: int, b: bool) { a + b > 0 }": "'a' is int and 'b' is bool",  # nobody uses it
    "k :: lemma(a: $T) { ensures a > 0 }": "'a' is T and '0' is int",
}
for number, (text, words) in enumerate(DEFINITIONS.items()):
    FILES[f"definition{number}/a.odin"] = f"package definition\n\n/* @Verif\n{text}\n*/\n"

# folder that it runs in, arguments, exit code, words that have to be there, words that mustn't be there
CASES = [
    ("good", ["."], 0, ["1 proved"], []),
    ("good", ["a.odin"], 0, ["next  proved"], []),
    ("good", ["./a.odin"], 0, ["next  proved"], []),
    ("good", ["../good/./a.odin"], 0, ["next  proved"], []),
    ("good", ["../good/"], 0, ["1 proved"], []),
    (".", ["good", "bad"], 1, ["2 proved", "1 wrong"], []),
    (".", ["empty"], 1, ["no .odin or .1prover files"], ["proved"]),
    (".", ["empty/readme.txt"], 1, ["is no .odin and no .1prover file"], []),
    (".", ["nowhere"], 1, ["there is no file or directory"], []),
    (".", ["good", "-only:nxt"], 1, ["there is no procedure or lemma 'nxt'"], []),
    (".", ["bad", "-only:right"], 0, ["1 proved"], ["wrong"]),
    (".", ["syntax"], 1, ["FAILED PARSING", "a.odin:3"], []),
    (".", ["lost"], 1, ["a.odin:3"], ["1 proved"]),
    (".", ["lonely"], 1, ["a.1prover:3", "there is no file"], []),
    (".", ["bad"], 1, ["WRONG in same", "1 proved, 1 wrong"], []),
    (".", ["bad", "-no-cache"], 1, ["1 proved, 1 wrong"], []),
    (".", ["clause"], 1, ["so maybe only this clause is wrong"], ["1 proved"]),
    (".", ["clause", "-test"], 1, ["invariant x == 0"], ["not broken by any run"]),
    (".", ["conditions"], 0, ["if no float is NaN or infinite: echo", "trusting fake: caller"], []),
    (".", ["conditions", "-strict"], 1, ["trusting others"], []),
    (".", ["good", "-strict"], 0, ["1 proved"], []),
    (".", ["callbacks"], 0, ["if 'f' isn't nil: call", "if 'f' ends and changes nothing: call"], ["nothing: call, call_pure"]),
    (".", ["callbacks", "-strict"], 1, ["1 of 2 proofs"], []),
    (".", ["given"], 1, ["with f = bump, a = [0], it returns 1", "NOT PROVED in quiet"], ["panic"]),  # what a procedure does that somebody passes isn't a mistake of the one that calls it
    (".", ["callbacks", "-strict", "-only:call_pure"], 0, ["1 proved"], []),
    ("sidecar", ["one.1prover"], 0, ["2 proved"], ["emit", "two_wrong"]),  # only its contracts, and not the others for the same code
    ("sidecar", ["."], 1, ["two_wrong"], []),
    (".", ["with_code"], 1, ["a.1prover:6", "code belongs into an .odin file", "1 proved"], []),
    (".", ["dots"], 1, ["expected the name of a procedure in 'next'", "there is no procedure 'add'", "next.add :: contract"], []),
    (".", ["opposite", "-strict", "-only:built"], 0, ["1 proved"], ["NaN"]),
    (".", ["opposite", "-only:loose"], 0, ["if no float is NaN or infinite"], []),
    (".", ["opposite", "-only:halved"], 1, ["Write '1.0/2'"], ["broken"]),
    (".", ["opposite", "-only:unknown_wrong,unknown_too"], 1, ["the opposite is proved", "NOT PROVED in unknown_too", "1 wrong, 1 not proved"], []),
    (".", ["opposite_axiom"], 0, ["relying on the axiom impossible"], ["the opposite is proved"]),
    (".", ["outside"], 1, ["a.odin:3", "comment"], ["1 proved"]),
    (".", ["links"], 1, ['needs the tag `verif:"heap"`'], []),
    (".", ["hints", "-disable:examples"], 1, ["loop 2 { invariant"], ["loop 1 {"]),
    (".", ["ask", "-ask:9: sum >= 0"], 0, ["YES"], []),
    (".", ["ask", "-ask:9: n < 50"], 1, [], ["YES"]),
    (".", ["blocked", "-ask:5: n < 50"], 1, ["BLOCKED"], ["YES"]),  # only because the assert before it stops everything else
    (".", ["ask", "-ask:9: sum == 7"], 1, [], ["YES"]),
    (".", ["exact"], 1, ["WRONG in tenth_wrong", "WRONG in block_wrong", "3 proved, 2 wrong"], []),
    (".", ["returns"], 1, ["it returns 3", 'it returns "hi"'], []),
    (".", ["older"], 0, ["NOTE", "h :: func(...) -> Nat", "1 proved"], []),
    (".", ["good", "-timout:3"], 1, ["did you mean 'timeout'"], []),
    (".", ["good", "-timeout:three"], 1, [], ["1 proved"]),
    (".", ["good", "-disable:nothing"], 1, [], ["1 proved"]),
    (".", ["good", "-cache:sometimes"], 1, [], ["1 proved"]),
    (".", ["-help"], 0, ["-timeout"], ["-trace"]),
    (".", ["-help:advanced"], 0, ["-trace"], []),
    *((".", [f"definition{number}"], 1, [words], []) for number, words in enumerate(DEFINITIONS.values())),
]


def run(home, folder, arguments):
    result = subprocess.run([BINARY, *arguments], cwd=folder, env=dict(os.environ, HOME=str(home)), text=True, capture_output=True, timeout=120)
    return result.returncode, result.stdout + result.stderr


def try_case(root, number, case):
    folder, arguments, code, wanted, unwanted = case
    home = root / f"home{number}"
    home.mkdir()
    found, text = run(home, root / folder, arguments)
    wrong = [f"exit {found} and not {code}"] if found != code else []
    wrong += [f"no '{words}'" for words in wanted if words not in text] + [f"'{words}'" for words in unwanted if words in text]
    return f"{folder}: 1prover {' '.join(arguments)}: {', '.join(wrong)}\n{text}" if wrong else ""


def cache_keeps_verdicts(root):
    """However the cache is used, the same comes out. And what only runs says nothing about proofs."""
    home, wrong = root / "cache", []
    home.mkdir()
    folders = ["good", "bad", "clause", "conditions", "callbacks"]

    def verdicts(*flags):
        code, text = subprocess.run([BINARY, *folders, "-json", *flags], cwd=root, env=dict(os.environ, HOME=str(home)), text=True, capture_output=True), ""
        report = json.loads(code.stdout)
        return {(row["file"], row["name"]): (row["result"], tuple(row["conditions"])) for row in report["theorems"]}, sum(row["from_cache"] for row in report["theorems"])

    first, fresh = verdicts()
    if fresh:
        wrong.append("an empty cache had something in it")
    for flags in ([], ["-cache:recheck"], ["-cache:refresh"], ["-cache:off"], ["-cache:read-only"], ["-test"], []):
        rows, cached = verdicts(*flags)
        if "-test" in flags:
            if any(result == "proved" for result, _ in rows.values()):
                wrong.append("-test says that something is proved")
        elif rows != first:
            wrong.append(f"{flags or 'again'} changed {[(name, first.get(name), rows[name]) for name in rows if rows[name] != first.get(name)]}")
        if not flags and cached == 0:
            wrong.append("nothing came from the cache")
    return "\n".join(wrong)


def cache_reads_definitions(root):
    """A proof that used an axiom, a func or a lemma is no proof any more when that says something else. What nobody uses is read too."""
    home, folder, wrong = root / "definitions", root / "axiom", []
    home.mkdir()
    folder.mkdir()
    text = """package axiom
/* @Verif
@(abstract)
g :: func(x: int) -> int
known :: axiom(x: int) { ensures g(x) == x + 1 }
h :: func(x: int) -> Zahl { Zahl(x) + 1 }
unused :: pred(a: int) { a > 0 }
*/
// @Verif ensures h(a) == Zahl(a) + 1
// @Verif ensures a < 100 ==> g(a) == a + 1
f :: proc(a: int) { }
"""
    for change, code in [(("", ""), 0), (("x + 1 }", "x + 2 }"), 1), (("", ""), 0), (("Zahl(x) + 1 }", "Zahl(x) + 2 }"), 1), (("{ a > 0 }", "{ a && true }"), 1), (("", ""), 0)]:
        (folder / "a.odin").write_text(text.replace(*change) if change[0] else text)
        found, out = run(home, folder, ["."])
        if found != code:
            wrong.append(f"after {change} the exit code is {found} and not {code}\n{out}")
    return "\n".join(wrong)


def main():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        for name, text in FILES.items():
            (root / name).parent.mkdir(exist_ok=True)
            (root / name).write_text(text)
        with ThreadPoolExecutor(3) as pool:
            found = list(pool.map(lambda pair: try_case(root, *pair), enumerate(CASES))) + [cache_keeps_verdicts(root), cache_reads_definitions(root)]
    failures = [one for one in found if one]
    print("\n\n".join(failures))
    print(f"{len(found) - len(failures)} of {len(found)} cases are right")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
