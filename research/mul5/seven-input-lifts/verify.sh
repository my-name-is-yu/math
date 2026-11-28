#!/usr/bin/env bash
# Replay the finite transfer and circuit certificates. --finite-only skips Lean.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
unset PYTHONOPTIMIZE
case "${1:-}" in ""|--finite-only) ;; *) echo "Usage: $0 [--finite-only]" >&2; exit 2 ;; esac
(( $# <= 1 )) || exit 2
tmpdir=$(mktemp -d)
trap 'rm -rf -- "$tmpdir"' EXIT
python3 -B verify_normalization.py
for source in one_direction two_directions audit_fifth; do
  "${CXX:-c++}" -O3 -std=c++20 "$source.cpp" -o "$tmpdir/$source"
done
"$tmpdir/one_direction"
"$tmpdir/two_directions" "$tmpdir/prefixes"
"$tmpdir/audit_fifth" "$tmpdir/prefixes"
python3 -B verify_lifts.py
python3 -B verify_slices.py
python3 -B verify_light_slices.py
python3 -B verify_boundary.py
if [[ ${1:-} == --finite-only ]]; then exit 0; fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
output=$(lean -o "$tmpdir/Witness.olean" Witness.lean)
printf '%s\n' "$output"
for theorem in circuits_correct cancellation; do
  grep -Fxq "'SevenInputLifts.$theorem' depends on axioms: [propext]" <<< "$output"
done
grep -Fxq "'SevenInputLifts.nonzero_cubic' depends on axioms: [propext, Quot.sound]" <<< "$output"

export LEAN_PATH="$tmpdir${LEAN_PATH:+:$LEAN_PATH}"
output=$(lean -o "$tmpdir/Radical.olean" Radical.lean)
printf '%s\n' "$output"
for theorem in flat_lower_of_radicals no_six_flat_circuit; do
  grep -Fxq "'SevenInputLifts.Radical.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"
done
output=$(lean Exceptional.lean)
printf '%s\n' "$output"
grep -Fxq "'SevenInputLifts.Exceptional.first_is_witness' depends on axioms: [propext, Quot.sound]" <<< "$output"
grep -Fxq "'SevenInputLifts.Exceptional.no_six_flat' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"
