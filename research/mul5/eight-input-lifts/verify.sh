#!/usr/bin/env bash
# Replay all claims in this package, including two independent history checks.
# --finite-only skips the Lean kernel checks. No upstream repository is fetched.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
unset PYTHONOPTIMIZE
case "${1:-}" in ""|--finite-only) ;; *) echo "Usage: $0 [--finite-only]" >&2; exit 2 ;; esac
(( $# <= 1 )) || exit 2
tmpdir=$(mktemp -d)
trap 'rm -rf -- "$tmpdir"' EXIT
run() {
  local start=$SECONDS
  printf '\n$'; printf ' %q' "$@"; printf '\n'
  "$@" || return "$?"
  printf 'Elapsed %ds\n' "$((SECONDS-start))"
}

for module in verify_lifts audit_lifts verify_examples field_sections audit_sections; do
  run python3 -B "$module.py"
done
for source in field_lower birth_early birth_four birth_five histories audit_histories; do
  run "${CXX:-c++}" -O3 -march=native -std=c++20 "$source.cpp" -o "$tmpdir/$source"
done
run "$tmpdir/field_lower"
run "$tmpdir/birth_early"
run "$tmpdir/birth_four" "$tmpdir/repairs"
run python3 -B audit_repairs.py "$tmpdir/repairs"
run "$tmpdir/birth_five"
run "$tmpdir/histories"
run "$tmpdir/audit_histories" 1 2 3 6 32 33 34 35 38 | tee "$tmpdir/fresh"
awk '$2=="fourth" { rows++; fifth+=$5; sixth+=$7 } END { exit !(rows==9 && fifth==12482 && sixth==0) }' "$tmpdir/fresh"
run "$tmpdir/audit_histories" --dependent 0 2697 > "$tmpdir/dependent"
grep -Fx 'SUM 2697 2697 63132 6216 0' "$tmpdir/dependent"
if [[ ${1:-} == --finite-only ]]; then exit 0; fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
export LEAN_PATH="$tmpdir${LEAN_PATH:+:$LEAN_PATH}"
for src in vendor/Flatten Witness Extension FreshPairs FirstThree FieldProjection; do
  run lean -o "$tmpdir/${src##*/}.olean" "$src.lean" | tee -a "$tmpdir/axioms"
done
grep ' depends on axioms:' "$tmpdir/axioms" > "$tmpdir/actual"
diff -u axioms.txt "$tmpdir/actual"
