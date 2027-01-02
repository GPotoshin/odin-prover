"""Compare proofs with native Odin results for the programs in programs.txt.

Every unmarked program must prove its observed result. No program may prove
either of the two false alternatives, including programs marked with '?'.

    python3 checks/check_programs.py [path-to-1prover] [names]
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CLAIMS = {"right": ("==", 0), "another": ("!=", 0), "one_more": ("==", 1)}


def read_programs(only):
    declarations, lines = (HERE / "programs.txt").read_text().split("\n====\n")
    programs = []
    for line in lines.splitlines():
        name, argument, body = line.split(" | ", 2)
        body = body.replace(" /* @Verif", "\n/* @Verif").replace("*/ for", "*/\nfor")
        programs.append((name.lstrip("?"), argument, body, name.startswith("?")))
    return declarations, [p for p in programs if not only or p[0] in only]


def main(binary, *only):
    declarations, programs = read_programs(only)
    with tempfile.TemporaryDirectory() as work:
        def write(package, clause, end=""):
            folder = Path(work) / package
            folder.mkdir()
            text = f"#+feature dynamic-literals\npackage {package}\nimport \"base:intrinsics\"\n" + ('import "core:fmt"\n' if end else "") + declarations + "\n"
            text += "".join(f"{clause(name, argument)}{name} :: proc(n: int) -> int {{ {body} }}\n" for name, argument, body, _ in programs)
            (folder / "programs.odin").write_text(text + end)
            return folder

        calls = "".join(f'\tfmt.println("{name}", {name}({argument}))\n' for name, argument, _, _ in programs)
        run = subprocess.run(["odin", "run", write("real", lambda name, argument: "", "main :: proc() {\n" + calls + "}\n"), f"-out:{work}/run", "-o:none"],
                             capture_output=True, text=True)
        if run.returncode:
            raise SystemExit(run.stdout[-500:] + run.stderr[:3000])
        real = {name: int(value) for name, value in map(str.split, run.stdout.splitlines())}

        def verdicts(claim):
            operator, more = CLAIMS[claim]
            folder = write(claim, lambda name, argument: f"// @Verif requires n == {argument}\n// @Verif ensures result {operator} {real[name] + more}\n")
            home = Path(work) / f"home_{claim}"
            home.mkdir()
            result = subprocess.run([binary, folder, "-all", "-cache:off", "-jobs:3"], capture_output=True, text=True, env=dict(os.environ, HOME=str(home)), timeout=300)
            return dict(re.findall(r"^  (\w+) +(proved|not proved|wrong clause|wrong|not verified)", result.stdout + result.stderr, re.M))

        with ThreadPoolExecutor(3) as pool:
            right, another, one_more = pool.map(verdicts, CLAIMS)
    false = [name for name, _, _, _ in programs if "proved" in (another.get(name), one_more.get(name))]
    lost = [f"{name} ({right.get(name)})" for name, _, _, is_open in programs if right.get(name) != "proved" and not is_open]
    won = [name for name, _, _, is_open in programs if right.get(name) == "proved" and is_open]
    print(f"{sum(right.get(name) == 'proved' for name, _, _, _ in programs)} of {len(programs)} programs proved")
    if won:
        print("these don't need their '?' any more:", *won)
    if false:
        print("SOMETHING FALSE IS PROVED:", *false)
    if lost:
        print("not proved any more:", *lost)
    return 1 if false or lost else 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parent / "1prover").resolve(), *sys.argv[2:]))
