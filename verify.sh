#!/usr/bin/env bash
# Run from the repository root using the pinned Linux toolchain.
set -euo pipefail

lake build
lake test
lake env lean -DwarningAsError=true Audit.lean
for module in Thresholds Recounts Review Florida Examples; do
  lake env leanchecker -v "$module"
  lake env leanchecker-paranoid -v "$module"
done

# Exercise the real entry point, including rejected inputs.
cli=.lake/build/bin/recount
check_result() {
  local expected="$1" actual
  shift
  actual=$("$cli" "$@")
  if [[ "$actual" != "$expected" ]]; then
    printf 'For %s, expected "%s" and got "%s"\n' "$*" "$expected" "$actual" >&2
    return 1
  fi
}
check_invalid() {
  local status=0
  "$cli" "$@" >/dev/null 2>&1 || status=$?
  if [[ "$status" -ne 2 ]]; then
    printf 'Expected exit 2 for %s, got %s\n' "$*" "$status" >&2
    return 1
  fi
}
check_result 'Maximum gap | machine 100 | manual 50' limits 20000
check_result 'Gap 50 of 9999 | outside both cutoffs | tie 50 | pass 51' pair 5024 4974 1
check_result 'Gap 50 of 10000 | machine cutoff only | tie 50 | pass 51' pair 5024 4974 2
check_result 'Tied pair | review needed' pair 10 10 0
check_result 'order required' machine measure 100 20000 written
check_result 'written exception' machine retention 100 20000 written
check_result 'order required' machine office 100 20000 oral
check_result 'outside threshold' machine office 101 20000
check_result 'review needed' manual office 5 2000 1 4 '?'
check_result 'order required' manual office 5 2000 1 4 5
check_result 'outside threshold' manual measure 51 20000 20 100 10
check_result 'Machine | order required
Manual | too few overvotes and undervotes' case office 52 20000 50 20000 15 35 51
check_result 'Machine | order required
Manual | order required' case office 52 20000 50 20000 15 35 50
check_result 'Machine | written exception | stop' case office 52 20000 50 20000 15 35 50 written none
check_result 'Machine | order required
Manual | written exception' case office 52 20000 50 20000 15 35 50 none written
check_result '2018 official final results | 67 counties | numerical comparison only
Governor | gap 32463 of 8220561 | machine cutoff only | counties within 0.5% 0
U.S. Senate | gap 10033 of 8190005 | within both cutoffs | counties within 0.5% 1
Agriculture | gap 6753 of 8059155 | within both cutoffs | counties within 0.5% 0' replay 2018
check_invalid pair 0 0 0
check_invalid limits 0
check_invalid machine office 0 0
check_invalid manual office 3 40 1 1 0
check_invalid machine office 101 100
check_invalid machine invalid 1 800
check_invalid manual office 1 400 -1 3 1
check_invalid case office 5 1000 2 1000 1 1 2 written
check_invalid pair 40 41.5 1
check_invalid replay 2020
echo 'CLI checks passed.'

# Export the named theorems and their transitive dependencies, without the CLI.
work=$(mktemp -d .lake/florida-check.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
mapfile -t roots < <(awk '/^theorem / {print "Florida." $2}' Thresholds.lean Recounts.lean Review.lean Florida.lean Examples.lean)
test "${#roots[@]}" -eq 88
printf 'Checking %d theorems and their dependencies.\n' "${#roots[@]}"
lake env leanexport Examples -- "${roots[@]}" > "$work/proofs.jsonl"
lake env con-ron --verified "$work/proofs.jsonl"
lake env con-leche --verified "$work/proofs.jsonl"
cat > "$work/nanoda.json" <<JSON
{
  "export_file_path": "$work/proofs.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": [],
  "print_success_message": true
}
JSON
lake env nanoda_bin "$work/nanoda.json"
