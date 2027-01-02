"""Verify the collection inventory from this checkout and a relocated copy."""

from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_kernel import HERE, ROOT, check
# The two byte searches use SIMD. core:time.diff now verifies through Duration.
TRUSTED = Counter("""mul_u64 div_u64 exp_f64 sqrt_f64 ln_f64 log2_f64 int_max int_range
                     swap sort sort_by_runtime sort_by_constant index_byte last_index_byte""".split()
                  + [f"unchecked_{way}_u{size}{order}" for way in ("get", "put") for size in (16, 32, 64) for order in ("le", "be")])


def verify(binary, home, *paths, mixed=False):
    run = subprocess.run(
        [binary, *paths, "-all", "-cache:refresh", "-json", "-jobs:4", "-budget:30s"],  # parse_i64_maybe_prefixed needs 14 s next to the others
        env=dict(os.environ, HOME=str(home)), capture_output=True, text=True, timeout=60,
    )
    report = json.loads(run.stdout)
    if mixed:
        if run.returncode != 1 or "different collections directories" not in report.get("error", ""):
            raise SystemExit(f"Expected conflicting roots to fail\n{run.stdout}")
        return
    if run.returncode:
        raise SystemExit(run.stderr + run.stdout)
    rows = report["theorems"]
    if any(t["from_cache"] for t in rows):
        raise SystemExit("Unexpected cached proof")
    print(paths[0], report["summary"], flush=True)
    return sorted((t["name"], t["result"], tuple(t["notes"])) for t in rows)


def main(binary):
    with tempfile.TemporaryDirectory() as work:
        home = Path(work)
        source = ROOT / "collections"
        copy = home / "copy" / "collections"
        shutil.copytree(source, copy)
        shutil.copy(ROOT / "built_in.1prover", copy.parent)
        original = verify(binary, home, source)
        trusted = Counter(name for name, result, _ in original if result == "trusted")
        if trusted != TRUSTED or Counter(t[1] for t in original) != {"proved": 214, "trusted": 26}:
            raise SystemExit(f"Review the changed collection inventory and trust set\n{original}")
        for name in ("hex_digit", "encode_rune", "decode_rune_in_string", "rune_count_in_string",
                     "decode_to_utf8", "day_of_week", "precise_clock_from_duration", "parse_int", "parse_u64_maybe_prefixed"):
            if (name, "proved", ()) not in original:
                raise SystemExit(f"Missing unconditional proof for {name}")
        for unit in ("seconds", "milliseconds", "microseconds", "minutes", "hours"):
            if not any(name == "duration_" + unit and verdict == "proved" for name, verdict, _ in original):
                raise SystemExit(f"Missing proof for duration_{unit}")
        for folder in (copy, copy / "core" / ".."):
            if verify(binary, home, folder) != original:
                raise SystemExit(f"Changed verdicts after moving to {folder}")
        bits = verify(binary, home, copy / "core/math/bits/bits.1prover")
        if len(bits) != 61 or Counter(bits) - Counter(original):
            raise SystemExit("The standalone bits inventory differs from the full run")
        verify(binary, home, source, copy, mixed=True)

        guards = HERE / "guards/collections"
        subprocess.run(["odin", "run", guards, f"-out:{home / 'guards'}"], check=True, timeout=30)
        report = check(binary, home, guards, {
            **dict.fromkeys(("unpack", "partial", "window", "measure", "read_part", "write", "unit", "no_write_through_snapshot"), "proved"),
            "omitted_wrong": "wrong", "bad_window": "wrong", "empty_read": "not proved",
            "misspelled": "not verified",
        }, "-budget:5000", message="The results are result0, result1")
        reasons = {t["name"]: t.get("reason", "") for t in report["theorems"]}
        if "out of bounds" not in reasons["empty_read"]:
            raise SystemExit(f"Unexpected refusals {reasons}")


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv) > 1 else "./1prover").resolve())
