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
for source in cover_slopes audit_slopes five_histories; do
  "${CXX:-c++}" -O3 -std=c++20 "local-cover/$source.cpp" -o "$tmpdir/$source"
done
python3 -B local-cover/verify_cover.py "$tmpdir/cover_slopes" "$tmpdir/audit_slopes"
python3 -B local-cover/verify_geometry.py
python3 -B local-cover/verify_twins.py
python3 -B local-cover/verify_exception.py
"$tmpdir/five_histories" > "$tmpdir/five-targets"
python3 -B local-cover/verify_five.py "$tmpdir/five-targets"
python3 -B local-cover/verify_solver.py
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
output=$(lean -o "$tmpdir/Exceptional.olean" Exceptional.lean)
printf '%s\n' "$output"
grep -Fxq "'SevenInputLifts.Exceptional.first_is_witness' depends on axioms: [propext, Quot.sound]" <<< "$output"
grep -Fxq "'SevenInputLifts.Exceptional.no_six_flat' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"

output=$(lean local-cover/Orbit.lean)
printf '%s\n' "$output"
grep -Fxq "'SevenInputLifts.Orbit.exceptional_one_orbit' depends on axioms: [propext, Quot.sound]" <<< "$output"
output=$(lean -o "$tmpdir/Flatten.olean" local-cover/Flatten.lean)
printf '%s\n' "$output"
grep -Fxq "'SevenInputLifts.Semantic.affine_product_quadratic' depends on axioms: [propext, Quot.sound]" <<< "$output"
for theorem in small_support_product flatten lower_to_quadratic; do
  grep -Fxq "'SevenInputLifts.Semantic.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"
done
output=$(lean local-cover/Section.lean)
printf '%s\n' "$output"
for theorem in extend_rank_one extend_two_radicals; do
  grep -Fxq "'SevenInputLifts.Semantic.$theorem' depends on axioms: [propext, Quot.sound]" <<< "$output"
done
output=$(lean local-cover/SemanticLower.lean)
printf '%s\n' "$output"
grep -Fxq "'SevenInputLifts.SemanticLower.no_six_semantic' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"

output=$(lean local-cover/RadicalTwins.lean)
printf '%s\n' "$output"
for theorem in same_radicals seven_is_exception; do
  grep -Fxq "'SevenInputLifts.RadicalTwins.$theorem' depends on axioms: [propext, Quot.sound]" <<< "$output"
done

output=$(lean local-cover/RadicalFrame.lean)
printf '%s\n' "$output"
for theorem in star_values_agree star_sums one_star_test; do
  grep -Fxq "'SevenInputLifts.RadicalFrame.$theorem' depends on axioms: [propext, Quot.sound]" <<< "$output"
done
grep -Fxq "'SevenInputLifts.RadicalFrame.no_six_from_one_bit' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"
