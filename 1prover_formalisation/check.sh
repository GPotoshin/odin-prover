#!/bin/sh
# From the repository root, run sh 1prover_formalisation/check.sh [path-to-1prover].
# Check the actual source, including core:strings and core:slice.
# Only time_of and is_provable may depend on the finite-float assumption. index_byte and last_index_byte
# are trusted without a proof (their bodies are SIMD), and the name helpers that prove
# through them say so in their notes; every other result must be proved and bare.
#
# Every check runs even when an earlier one fails, so one broken contract doesn't hide the state of
# the rest. The failures are counted, and the script exits 1 at the end if there are any.
set -eu
binary=${1:-./1prover}
[ -x "$binary" ] || { echo "there is no $binary"; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

failures=0
checks=0

check() {
	name=$1
	targets=$2
	shift 2
	checks=$((checks + 1))
	if ! "$binary" "$@" -all -cache:refresh -json >"$tmp/results" 2>"$tmp/log"; then
		printf 'FAIL %s: not everything was proved\n' "$name"
		found=$(grep -E 'NOT VERIFIED|NOT PROVED|WRONG|BLOCKED' "$tmp/log" || true)
		if [ -n "$found" ]; then printf '%s\n' "$found" | sed 's/^/  /'
		else sed 's/^/  /' "$tmp/log"; fi
		failures=$((failures + 1))
		return 0
	fi
	python3 - "$tmp/results" "$name" "$targets" <<'PY' || failures=$((failures + 1))
import json, sys

path, name, targets = sys.argv[1:]
with open(path) as f:
    report = json.load(f)
rows = report["theorems"]
if sorted(t["name"] for t in rows) != sorted(targets.split()):
    sys.exit(f"{name} returned unexpected targets {[t['name'] for t in rows]}")
trusted = {"index_byte", "last_index_byte"}
trusting = {"without_file": ["trusting index_byte"],
            "name_in_file": ["trusting index_byte, last_index_byte"]}
for row in rows:
    if row["name"] in trusted:
        verdict, notes = "trusted", ["without a proof"]
    else:
        verdict = "proved"
        notes = (["if no float is NaN or infinite"] if row["name"] in ("time_of", "is_provable")
                 else trusting.get(row["name"], []))
    if row["result"] != verdict or row["from_cache"] or row["notes"] != notes:
        sys.exit(f"{name} returned an unexpected verdict for {row}")
for message in report["messages"]:
    if message["kind"] in {"NOT VERIFIED", "NOT PROVED", "WRONG"}:
        sys.exit(f"{name} emitted an unexpected diagnostic {message}")
if not report["proved"]:
    sys.exit(f"{name} did not prove")
print(name, report["summary"])
PY
}

dir=1prover_formalisation
core="is_inside union_of product_of interval_sum interval_difference plus is_source is_part_of_name is_number_type output_for has_suffix"
more="minus end_of_digits end_of_float part_of_place is_built_in_call basic_name time_of is_provable new_name_of is_promise is_help is_given is_name_byte ieee_predicate"
samples="number truth"
witnesses="atoms_in is_atom_in without_atom contains linear_search gcd quotient_of"
limits="power_modulo size_of_type time_for"
names="without_file name_in_file index_byte last_index_byte lookup_position"
views="has_only_values is_union is_float is_just_a_name is_exact_type is_proved is_exact gives_int name_of_result is_proved_as_before number_of_named_results has_named_results"
answers="after_answers"
functions="exact_function_named is_exact_function"
goals="step is_same_clause is_same_goal itself swapped passed_on goal_swapped whole_passed_on"
messages="is_failure"
intervals="limits_of"
report="note_time"
predicates="is_inductive is_map_type is_map is_list is_known is_about_code without_type can_try_again"
all="$core $more $samples $witnesses $limits $names $views $intervals $report $predicates $answers $functions $goals $messages"
check core "$core" "$dir/core.1prover"
check more "$more" "$dir/more.1prover"
check samples "$samples" "$dir/samples.1prover"
check witnesses "$witnesses" "$dir/witnesses.1prover"
check limits "$limits" "$dir/limits.1prover"
check names "$names" "$dir/names.1prover"
check views "$views" "$dir/views.1prover"
check intervals "$intervals" "$dir/intervals.1prover"
check report "$report" "$dir/report.1prover"
check predicates "$predicates" "$dir/predicates.1prover"
check answers "$answers" "$dir/answers.1prover"
check functions "$functions" "$dir/functions.1prover"
check goals "$goals" "$dir/checks/goals.1prover"
check messages "$messages" "$dir/checks/messages.1prover"
check folder "$all" "$dir"
# Multiple arguments, including aliases for the same file, form a set.
check mixed "$all" "$dir/more.1prover" "$dir" "$PWD/$dir/core.1prover"

if [ "$failures" -ne 0 ]; then
	printf '\n%d of %d checks failed\n' "$failures" "$checks"
	exit 1
fi
printf '\nall %d checks passed\n' "$checks"
