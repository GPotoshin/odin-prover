#!/usr/bin/env python3
"""Prove everything in test/, and compare it with what the notes say.

What isn't proved has to be in the section "Still open" of the FRICTIONS.md next to it. So a proof that gets lost is an error here, until somebody
accepts it with --accept, which writes these sections. Nobody has to keep them up to date by hand.

    python3 test/verdicts.py --only test/toccata/ropes    one folder
    make verdicts                                         everything, and test/STATUS.md
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
NEGATIVE = "test/wrong"
STILL_OPEN = "Still open"
REFUSALS = ("wrong", "wrong clause", "not proved", "not verified")
RESULTS = ("proved", "trusted", "supposed", "found") + REFUSALS


def units():
    for path in sorted((ROOT / "test").iterdir()):
        if path.name == "toccata":
            yield from (str(p.relative_to(ROOT)) for p in sorted(path.iterdir()) if p.is_dir() and any(q.suffix in (".odin", ".1prover") for q in p.iterdir()))
        elif path.is_dir() or path.suffix in (".odin", ".1prover"):
            yield str(path.relative_to(ROOT))


def parse(unit, seconds, code, out, err):
    try:
        report = json.loads(out)
    except ValueError:
        report = {"error": "missing or invalid JSON. " + err[-220:]}
    rows = report.get("theorems", [])
    for row in rows:
        row["file"] = row["file"].removeprefix(str(ROOT) + "/")
        if row["result"] in REFUSALS:
            messages = [m["text"] for m in report["messages"] if m["theorem"] == row["name"]
                        and m["file"].removeprefix(str(ROOT) + "/") == row["file"]]
            if not row.get("reason"):
                row["reason"] = " / ".join(dict.fromkeys(messages or row["notes"]))
            if "budget" in row["reason"]:
                unresolved = [m for m in messages if m.startswith("unresolved check") and not m.endswith("::")]
                if unresolved:
                    row["reason"] += " — " + unresolved[0].removeprefix("unresolved check — ")
    error = report.get("error", "")
    broken = [m["file"] for m in report.get("messages", []) if m["kind"] == "DOESN'T COMPILE"]
    if broken:
        error = f"{broken[0]} doesn't compile. {error}"
    if report.get("interrupted") or code not in (0, 1, 2):
        error = f"interrupted or abnormal exit {code}. {error}"
    elif report.get("exit_code", code) != code:
        error = "inconsistent exit status"
    elif not rows and not error:
        error = "empty report"
    return dict(unit=unit, seconds=round(seconds, 2), exit=code, rows=rows, error=error,
                lines=report.get("lines", 0), milliseconds=report.get("milliseconds", 0))


def run(unit, args, extra=()):
    start = time.monotonic()
    command = [args.binary, unit, "-all", "-cache:refresh", f"-jobs:{args.workers}",
               f"-budget:{args.budget}", f"-timeout:{args.timeout}", "-json", *extra]
    try:
        p = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=args.timeout + 30)
        return parse(unit, time.monotonic() - start, p.returncode, p.stdout, p.stderr)
    except subprocess.TimeoutExpired:
        return parse(unit, time.monotonic() - start, -9, "", "external timeout")


def negative_inventory():
    # check_status_wrong is an executable test driver with no contract.
    return Counter((str(p.relative_to(ROOT)), name)
                   for p in (ROOT / NEGATIVE).rglob("*") if p.suffix in (".odin", ".1prover")
                   for name in re.findall(r"(?m)^\s*(\w+_wrong)\s*::(?!\s*contract)", p.read_text())
                   if name != "check_status_wrong")


def frictions(unit):
    p = ROOT / unit
    return (p if p.is_dir() else p.parent) / "FRICTIONS.md"


def audit(result, without_facts=False):
    """Without the built-in facts a true lemma can fail, and only the false claims say something."""
    unit, rows = result["unit"], result["rows"]
    if not rows and not result["error"]:
        yield "no proposition rows"
    if result["error"]:
        yield result["error"]
    elif result["seconds"] > result["milliseconds"] / 1000 + 10:
        yield f"1prover was done after {result['milliseconds'] / 1000:.1f} s, and something held its output for {result['seconds']:.1f} s"
    if unit == NEGATIVE:
        wanted = negative_inventory()
        actual = Counter((r["file"], r["name"]) for r in rows if r["name"].endswith("_wrong"))
        if wanted != actual:
            yield f"negative inventory mismatch. Missing {wanted - actual}, unexpected {actual - wanted}"
    path = frictions(unit)
    open_ones = names_still_open(path)
    for r in rows:
        name, verdict = r["name"], r["result"]
        if verdict not in RESULTS or r.get("from_cache"):
            yield f"{name} returned {verdict} or used cache"
        if verdict in REFUSALS and not r.get("reason"):
            yield f"{name} has no diagnostic"
        if unit == NEGATIVE and name.endswith("_wrong"):
            if verdict not in REFUSALS:
                yield f"false claim {name} returned {verdict}"
            continue
        if verdict in REFUSALS and not without_facts:
            if name not in open_ones:
                yield f"{name} ({r['file']} {r['line']}) is {verdict}, and {path.relative_to(ROOT)} doesn't have it under '{STILL_OPEN}'"


def names_still_open(path):
    section = path.read_text().partition(f"\n## {STILL_OPEN}\n")[2].partition("\n## ")[0] if path.exists() else ""
    return re.findall(r"(?m)^- `([^`]+)`", section)


def accept(results):
    """Writes what isn't proved into the note of its folder, and takes the section out where everything is."""
    notes = {}
    for s in results:
        rows = [r for r in s["rows"] if r["result"] in REFUSALS and not (s["unit"] == NEGATIVE and r["name"].endswith("_wrong"))]
        notes.setdefault(frictions(s["unit"]), []).extend(rows)
    for path, rows in notes.items():
        old = path.read_text() if path.exists() else ""
        before, _, rest = old.partition(f"\n## {STILL_OPEN}\n")
        after = rest.partition("\n## ")
        text = before.rstrip("\n") + "\n" + (f"\n## {after[2]}" if after[1] else "")
        if rows:
            lines = [f"- `{r['name']}` is {r['result']}: {' '.join(r['reason'].split())}" for r in dict(((r["file"], r["name"]), r) for r in rows).values()]
            section = f"## {STILL_OPEN}\n\n" + "\n".join(lines) + "\n"
            title, _, body = (text if old else f"# {path.parent.name}\n").partition("\n## ")
            text = title.rstrip("\n") + "\n\n" + section + (f"\n## {body}" if body else "")
        if text != old and (old or rows):
            path.write_text(text)
            print(f"{path.relative_to(ROOT)}: {len(rows)} still open")


def declared(results):
    return [r for s in results for r in s["rows"] if r["file"].startswith("test/") and r["result"] != "found"]


def compare_proofs(previous, results):
    """Keep the original examples visible when new helper lemmas change the denominator."""
    def inventory(units):
        rows = declared(s for s in units if s["unit"] != NEGATIVE)
        by_name = {}
        for r in rows:
            path = re.sub(r"\.odin-prover$", ".1prover", r["file"])
            key = path, r["name"]
            if key in by_name:
                raise ValueError(f"ambiguous declaration {path} {r['name']}")
            by_name[key] = r
        return by_name

    before, after = inventory(previous), inventory(results)
    if not before or any(s["error"] for s in previous):
        raise ValueError("the baseline is empty or contains an incomplete run")
    problems = []
    proved = gained = 0
    for key, old in before.items():
        label = " ".join(key)
        if key not in after:
            problems.append(f"missing baseline declaration {label}")
            continue
        new = after[key]
        if new["result"] == "proved":
            proved += 1
            gained += old["result"] != "proved"
            if (old["result"] == "proved" and "if it terminates" not in old["notes"]
                    and "if it terminates" in new["notes"]):
                problems.append(f"new termination assumption for {label}")
        elif old["result"] == "proved":
            problems.append(f"lost proof of {label} ({new['result']})")
    print(f"Outside `test/wrong`, {proved:,} of {len(before):,} baseline declarations proved "
          f"({proved / len(before):.2%}), including {gained} newly proved.")
    return problems


def proof_rate(results):
    rows = declared(s for s in results if s["unit"] != NEGATIVE)
    if not rows:
        return ""
    proved = [r for r in rows if r["result"] == "proved"]
    conditional = sum("if it terminates" in r["notes"] for r in proved)
    assumed = sum(r["result"] in ("trusted", "supposed") for r in rows)
    return (f"Outside `test/wrong`, {len(proved):,} of {len(rows):,} declarations proved "
            f"({len(proved)/len(rows):.2%}). Of these, {conditional} assume termination. "
            f"The rate excluding those proofs is {(len(proved)-conditional)/len(rows):.2%}. "
            f"The denominator includes {assumed} trusted or supposed declarations.")


def status(results, config, problems):
    direct = Counter(r["result"] for r in declared(results))
    counts = Counter(r["result"] for s in results for r in s["rows"])
    conditional = sum("if it terminates" in r["notes"] for s in results for r in s["rows"])
    provenance = []
    if "binary_sha256" in config:
        provenance += [f"Prover SHA-256 `{config['binary_sha256']}`. "
                       f"Up to {config['jobs']} units ran concurrently.", ""]
    if config.get("reruns"):
        provenance += [f"{len(config['reruns'])} units seemed to have lost a proof, and ran once more alone. The better of both runs counts.", "",
                       ", ".join(f"`{u}`" for u in config["reruns"]) + ".", ""]
    out = ["# Verification results", "",
           f"{config['date']} · {len(results)} units · **{sum(direct.values())} declared propositions**", "",
           ", ".join(f"{direct[k]} {k}" for k in RESULTS if direct[k]) + ".", "",
           proof_rate(results), "",
           f"The table includes {counts['found']} inferred lemmas and "
           f"{sum(counts.values()) - sum(direct.values()) - counts['found']} imported results "
           f"for {sum(counts.values())} rows in total. Imports can appear in more than one unit.", "",
           f"{conditional} proofs assume termination. A proof can also depend on trusted clauses, axioms or finite floats. "
           "Use the JSON notes for each proof to inspect its assumptions.", "",
           "**Wrong** means that a run of the code breaks a promise. **Wrong clause** means that a run breaks an invariant or an assertion, "
           "and nothing that the procedure promises. **Not proved** means the search was inconclusive. "
           "**Not verified** means the verifier could not check the code or specification. "
           "Trusted and supposed statements are assumptions. Found lemmas are inferred.", "",
           f"Each unit ran with `-all -cache:refresh -jobs:{config['workers']} -budget:{config['budget']} -timeout:{config['timeout']} -json`. "
           "Each search counts elapsed time summed across active solver attempts. The timeout covers the proof phase of a unit.", "",
           *provenance,
           "## Incomplete runs and reporting errors", "", *(problems or ["None."]), "",
           "## Units", "", "| Unit | Rows | Proved | Trusted or supposed | Found | Wrong | Not proved, or a wrong clause | Not verified | Seconds |",
           "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for s in results:
        c = Counter(r["result"] for r in s["rows"])
        out.append(f"| `{s['unit']}` | {len(s['rows'])} | {c['proved']} | {c['trusted']+c['supposed']} | "
                   f"{c['found']} | {c['wrong']} | {c['not proved']+c['wrong clause']} | {c['not verified']} | {s['seconds']:.2f} |")
    out += ["", "## Assumptions and conditional results", ""]
    for r in declared(results):
        if r["result"] in ("trusted", "supposed") or r["result"] == "proved" and r["notes"]:
            notes = ", ".join(r["notes"]) or "assumed by declaration"
            out.append(f"- `{r['name']}` ({r['file']} {r['line']}) — **{r['result']}** — {notes}")
    out += ["", "## Refusals", "", "A documented refusal counts toward coverage. It establishes no proof.",
            "The [negative controls](wrong/FRICTIONS.md) are listed separately below."]
    for s in results:
        rows = [r for r in s["rows"] if r["result"] in REFUSALS]
        if not rows:
            continue
        out += ["", f"### `{s['unit']}`", ""]
        if s["unit"] == NEGATIVE:
            out += ["<details><summary>Deliberately false contracts and their helpers</summary>", ""]
        for r in rows:
            reason = " ".join(r["reason"].split())
            out.append(f"- `{r['name']}` ({r['file']} {r['line']}) — **{r['result']}** — {reason}")
        if s["unit"] == NEGATIVE:
            out += ["", "</details>"]
    out += ["", "Regenerate with `make verdicts`. For one folder use `python3 test/verdicts.py --only test/toccata/ropes`.", ""]
    (ROOT / "test/STATUS.md").write_text("\n".join(out))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=4, help="concurrent units")
    parser.add_argument("--workers", type=int, default=1, help="prover jobs per unit")
    parser.add_argument("-b", "--budget", type=int, default=5000)
    parser.add_argument("-t", "--timeout", type=int, default=240)
    parser.add_argument("--only", default="", help="comma separated unit prefixes")
    parser.add_argument("--binary", default=os.environ.get("PROVER", str(ROOT / "1prover")))
    parser.add_argument("--write", action="store_true", help="write test/STATUS.md")
    parser.add_argument("--accept", action="store_true", help="write what isn't proved into the FRICTIONS.md of its folder")
    parser.add_argument("--dump", type=Path)
    parser.add_argument("--from", dest="saved", type=Path)
    parser.add_argument("--baseline", type=Path, help="check for missing declarations and lost proofs against a previous full JSON dump")
    parser.add_argument("--date", default=time.strftime("%Y-%m-%d"))
    parser.add_argument("--negative", action="store_true", help="check the negative inventory in all three modes")
    args = parser.parse_args()
    if args.baseline and (args.only or args.negative):
        parser.error("--baseline needs a full audit")
    if args.baseline and args.dump and args.baseline.resolve() == args.dump.resolve():
        parser.error("choose a separate --dump path to preserve the baseline")
    if args.jobs < 1 or args.workers < 1 or args.timeout < 1 or args.budget < 0:
        parser.error("jobs, workers and timeout must be positive, budget must be nonnegative")
    if args.negative:
        errors = []
        for flags in [(), ("-disable:examples",), ("-disable:examples,lemmas",)]:
            result = run(NEGATIVE, args, flags)
            errors.extend(f"{flags} {e}" for e in audit(result, "lemmas" in "".join(flags)))
        if errors:
            sys.exit("\n".join(errors))
        print(f"None of the {sum(negative_inventory().values())} false claims is proved, in all three modes")
        return
    chosen = [u for u in units() if u.startswith(tuple(args.only.split(",")))]
    if not chosen:
        parser.error("no matching units")
    if args.write and args.only:
        parser.error("a partial run cannot replace test/STATUS.md")
    if args.saved:
        dump = json.loads(args.saved.read_text())
        results, config = dump["results"], dump["config"]
        if args.only:
            results = [s for s in results if s["unit"] in chosen]
    else:
        binary = shutil.which(args.binary)
        if not binary:
            parser.error(f"cannot find prover executable {args.binary}")
        args.binary = str(Path(binary).resolve())
        config = {k: getattr(args, k) for k in ("date", "budget", "timeout", "workers", "jobs")}
        config["binary_sha256"] = hashlib.sha256(Path(args.binary).read_bytes()).hexdigest()
        results = []
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for i, done in enumerate(as_completed([pool.submit(run, u, args) for u in chosen]), 1):
                s = done.result()
                results.append(s)
                print(f"[{i}/{len(chosen)}] {s['unit']} {s['seconds']}s {len(s['rows'])} rows {s['error']}", flush=True)
        # A busy computer can cost a proof. So whatever seems to be lost is tried again alone, and the better of the two counts.
        config["reruns"] = sorted(s["unit"] for s in results if any(audit(s))) if len(chosen) > 1 else []
        for i, s in enumerate(results):
            if s["unit"] in config["reruns"]:
                results[i] = min(s, run(s["unit"], args), key=lambda x: (bool(x["error"]), sum(y["result"] in REFUSALS for y in x["rows"])))
                print(f"again, alone: {s['unit']}", flush=True)
        if hashlib.sha256(Path(args.binary).read_bytes()).hexdigest() != config["binary_sha256"]:
            parser.error("prover executable changed during the sweep")
    results.sort(key=lambda s: s["unit"])
    if args.dump:
        args.dump.write_text(json.dumps(dict(config=config, results=results), indent=1))
    if args.accept:
        accept(results)
    problems = [f"{s['unit']} — {e}" for s in results for e in audit(s)]
    if args.baseline:
        try:
            previous = json.loads(args.baseline.read_text())["results"]
            problems.extend(compare_proofs(previous, results))
        except (OSError, KeyError, TypeError, ValueError) as error:
            parser.error(f"cannot compare proof inventories ({error})")
    if Counter(s["unit"] for s in results) != Counter(chosen):
        problems.append("unit inventory does not match the selected suite")
    if not args.only:
        # Count independently of solver strategy, imports and inferred lemmas.
        identities = {(r["file"], r["line"], r["name"]) for r in declared(results)}
        if len(identities) < 1938 or len(identities) != len(declared(results)):
            problems.append(f"declared inventory changed or incomplete ({len(identities)} unique entries)")
    if args.write and not problems:
        status(results, config, problems)
    for problem in problems:
        print(problem)
    if not args.only and not problems:
        print(proof_rate(results))
    print(f"{len(results)} units, {len(declared(results))} declarations, "
          f"{sum(len(s['rows']) for s in results)} rows, {len(problems)} audit errors")
    sys.exit(int(bool(problems)))


if __name__ == "__main__":
    main()
