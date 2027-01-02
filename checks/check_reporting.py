"""Check that the CLI, JSON report and suite audit agree on proof outcomes."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import os

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "test"))
import verdicts


def main(binary):
    def check(code, *args):
        p = subprocess.run([binary, *args, "-json", "-cache:refresh", "-jobs:2"], cwd=ROOT, timeout=35,
                           capture_output=True, text=True, env=env)
        report = json.loads(p.stdout)
        if p.returncode != code or report["exit_code"] != code or report["interrupted"] != (code == 124):
            sys.exit(f"Exit status mismatch for {args}\n{p.stderr}")
        if code and report["proved"]:
            sys.exit(f"Unexpected success for {args}")
        return report

    with tempfile.TemporaryDirectory() as work:
        env = dict(os.environ, HOME=work)
        # A failed check of a predicate body used to be retried with literal
        # arguments, leaving an error message alongside a successful verdict.
        types = ("checks/guards/static_types", "-strict", "-disable:examples")
        single = check(1, *types, "-only:call_literals")
        assert single["counts"] == {"invalid": 1} and len(single["messages"]) == 1
        assert "i8" in single["messages"][0]["text"] and "u8" in single["messages"][0]["text"]
        valid = "literal converted exact same_width pair_ok result_ok slice_ok byte_literal byte_cast groups".split()
        invalid = ("call_literals call_variables cast_word cast_int cast_float fraction result_type "
                   "pair_bad arity_bad return_bad slice_bad int_cast int_var").split()
        report = check(1, *types)
        assert {t["name"]: t["status"] for t in report["theorems"]} == {
            **dict.fromkeys(valid, "proved"), **dict.fromkeys(invalid, "invalid")}
        assert sorted(m["theorem"] for m in report["messages"]) == sorted(invalid)
        assert check(0, *types, "-only:" + ",".join(valid))["proved"]
        # A literal beside an exact number once switched the clause off, and the message still counted 20000 runs for it.
        exact = check(1, "test/wrong/language/types/exact_elements")
        assert {t["status"] for t in exact["theorems"]} == {"refuted"}, exact["counts"]
        # A lemma that was only tried as a help is no news, and a budget that runs out says nothing about the truth.
        helper = Path(work) / "helper.1prover"
        helper.write_text("""package helper
impossible :: lemma() { ensures exists k in 0..<4 :: k == 5 }
@(abstract)
seq :: func(n: Zahl) -> Real
limit :: lemma() {
	requires forall n: Zahl :: n >= 0 ==> seq(n) <= seq(n+1) && seq(n) <= 1
	ensures exists x: Real :: (forall n: Zahl :: n >= 0 ==> seq(n) <= x) && (forall eps: Real :: eps > 0 ==> (exists n: Zahl :: n >= 0 && seq(n) > x-eps))
}
""")
        open_one = check(1, helper, "-only:limit", "-budget:1s", "-disable:examples")
        assert {m["theorem"] for m in open_one["messages"]} == {"limit"}
        assert all("isn't always true" not in m["text"] for m in open_one["messages"] if m["kind"] == "STOPPED")
        assert any(m["theorem"] == "impossible" and m["kind"] == "WRONG" for m in check(1, helper, "-only:impossible")["messages"])
        missing_type = Path(work) / "missing_type.1prover"
        missing_type.write_text("package missing_type\nbad :: pred(f: proc(x) -> bool) { f == f }\n")
        assert "procedure parameter" in json.dumps(check(1, missing_type)["messages"])
        assert check(0, "test/max.odin")["proved"]
        assert check(1, "test/max.odin", "-budget")["error"]
        assert check(1, "test/max.odin", "-only:missing")["messages"]
        assert check(1, work + "/missing.odin")["error"]
        assert check(0, "test/test.odin")["proved"]
        # Keep the original false maximum claim as a negative reporting fixture.
        wrong = Path(work) / "max_wrong.odin"
        correct = (ROOT / "test/test.odin").read_text()
        contract = "ensures result >= a && result >= b\nensures result == a || result == b"
        assert correct.count(contract) == 1
        wrong.write_text(correct.replace(contract, "ensures max(a, b) == a"))
        assert check(1, wrong)["theorems"][0]["result"] == "wrong"
        # Explaining the three conjuncts must preserve the single original check.
        parts = Path(work) / "parts.odin"
        parts.write_text("""package parts
Node :: struct { left, right: ^Node, value: int }
/* @Verif
positive :: pred(t: ^Node) -> bool {
    t == nil || (t.value > 0 && positive(t.left) && positive(t.right))
}
unjustified :: lemma(t: ^Node) { ensures positive(t) }
*/
""")
        report = check(1, parts, "-disable:examples")
        assert report["theorems"][0]["result"] == "not proved"
        assert "t.value > 0" in json.dumps(report["messages"])
        cases = Path(work) / "cases.odin"
        cases.write_text("""package cases

// @Verif requires p && q
// @Verif ensures result
both :: proc(p, q: bool) -> bool { return p }

// @Verif requires p || q
// @Verif ensures result
either :: proc(p, q: bool) -> bool { return p }

// @Verif requires 0 < x && x < 0
// @Verif ensures result > 0
empty :: proc(x: int) -> int { return x }
""")
        report = check(1, cases)
        assert {t["name"]: t["result"] for t in report["theorems"]} == {
            "both": "proved", "either": "wrong", "empty": "not verified"}
        # Array equality is bounded by the Odin length, including inside
        # records. Every scalar field must agree as well.
        arrays = Path(work) / "array_cases.odin"
        arrays.write_text("""package array_cases

Pair :: struct { coords: [2]u8, z: u8 }

// @Verif ensures result == p.coords.x && result == p.coords.r
first :: proc(p: Pair) -> u8 { return p.coords[0] }

// @Verif ensures result == p
duplicate :: proc(p: Pair) -> Pair { return Pair{{p.coords.r, p.coords.y}, p.z} }

// @Verif ensures result == p
swapped :: proc(p: Pair) -> Pair { return Pair{{p.coords.y, p.coords.x}, p.z} }

// @Verif ensures result == p
changed :: proc(p: Pair) -> Pair { return Pair{p.coords, p.z + 1} }

// @Verif ensures result == a.z
outside :: proc(a: [2]u8) -> u8 { return a.x }

// @Verif ensures result == a.x
too_long :: proc(a: [5]u8) -> u8 { return a[0] }
""")
        report = check(1, arrays)
        assert {t["name"]: t["result"] for t in report["theorems"]} == {
            "first": "proved", "duplicate": "proved", "swapped": "wrong", "changed": "wrong",
            "outside": "not verified", "too_long": "not verified"}
        # The nonempty branch repeats len(a) > 0 after checking pop.
        # The empty branch must retain its counterexample even when batched.
        for mode in [(), ("-show:checks",)]:
            row = check(1, "test/wrong", "-only:pop_wrong", *mode)["theorems"][0]
            assert row["result"] == "wrong" and "result >= 0" in row["reason"]
        row = check(1, "test/wrong", "-only:own_delete_wrong")["theorems"][0]
        assert "delete" in row["reason"] and "loop" in row["reason"]
        report = check(2, "test/prover", "-only:resolve")
        assert any("if it terminates" in r["notes"] for r in report["theorems"])
        report = check(124, "test/advent", "-timeout:1")
        assert len(report["theorems"]) >= 54 and any("-timeout" in r.get("reason", "") for r in report["theorems"])
        assert list(verdicts.audit(verdicts.parse("test/advent", 1, 124, json.dumps(report), "")))
        assert list(verdicts.audit(verdicts.parse("test/advent", 1, 1, "", "")))
        assert list(verdicts.audit(dict(unit="test/wrong", rows=[], error="", seconds=1, milliseconds=1000)))
        held = dict(unit="test/advent", rows=[], error="", seconds=25, milliseconds=1000)
        assert any("held its output" in e for e in verdicts.audit(held))
        rows = [dict(file="test/" + f, name="max", result="proved", notes=[]) for f in ("max.odin", "test.odin")]
        assert len(verdicts.parse("test", 0, 0, json.dumps(dict(theorems=rows)), "")["rows"]) == 2
    print("Reporting checks passed")


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv) > 1 else "./1prover").resolve())
