"""Parses all clauses of this repository: the .1prover files, and the comments with @Verif in Odin files."""

from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CLAUSE = re.compile(r"\s*(requires|ensures|invariant|decreases|modifies|assert|use|label|ghost|witness|where|trusted)\b")
COMMENT = re.compile(r'"(?:[^"\\\n]|\\.)*"|`[^`]*`|\'(?:[^\'\\\n]|\\.)+\'|//[^\n]*|/\*.*?\*/', re.S)


def files(suffix):
    return [p for p in sorted(ROOT.rglob("*" + suffix)) if "playground" not in p.parts]


def comments(path):
    """Like parse_spec() in clause_parser.odin: after a line with @Verif the next ones don't need it, if they begin like a clause."""
    source, inside = path.read_text(), None
    for m in COMMENT.finditer(source):
        text, line = m.group(), source.count("\n", 0, m.start()) + 1
        if text[:2] not in ("//", "/*"):
            continue
        is_line = text[1] == "/"
        text = text[2:] if is_line else text[2:-2]
        is_verif = re.match(r"\s*(@Real\s+)?@Verif(?!\w)", text)
        if is_verif or is_line and inside == line - 1 and CLAUSE.match(text):
            yield line, text
        inside = line if is_line and (is_verif or inside == line - 1) else None


def main():
    subprocess.run(["tree-sitter", "test"], cwd=HERE, check=True, stdout=subprocess.DEVNULL)
    missing = [name for name in re.findall(r"(?m)^(?:@\(\w+\) )?(\w+) +:: +(?:pred|func|axiom)", (ROOT / "built_in.1prover").read_text())
               if f'"{name}"' not in (HERE / "queries/highlights.scm").read_text()]
    if missing:
        raise SystemExit(f"queries/highlights.scm doesn't know {missing}, and built_in.1prover does")
    with tempfile.TemporaryDirectory() as work:
        places = {str(p): str(p.relative_to(ROOT)) for p in files(".1prover")}
        for path in files(".odin"):
            for line, text in comments(path):
                copy = Path(work) / f"{len(places)}.1prover"
                copy.write_text(text)
                places[str(copy)] = f"{path.relative_to(ROOT)}:{line}"
        (Path(work) / "paths").write_text("\n".join(places) + "\n")
        run = subprocess.run(["tree-sitter", "parse", "-q", "--paths", f"{work}/paths"], cwd=HERE, capture_output=True, text=True)
    wrong = [f"{places[l.split()[0]]}: {l[l.index('('):]}" for l in run.stdout.splitlines() if l.startswith("/")]
    if wrong or run.returncode:
        raise SystemExit("\n".join(wrong) or run.stderr)
    print(f"{len(places)} files and comments parsed")


if __name__ == "__main__":
    main()
