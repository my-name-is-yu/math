#!/usr/bin/env bash
# Verify the field lists, every stated input section, the flag bounds and their Lean recurrence.
# Literature and written assumptions entering the unrestricted bounds are listed in CLAIMS.md.
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
case "${1:-}" in ""|--lean-only|--finite-only) ;; *) exit 2 ;; esac
(( $# <= 1 )) || exit 2
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ ${1:-} != --lean-only ]]; then
  python3 -B verify_field_terminal.py
  python3 -B audit/verify_terminal_sets.py
  python3 -B verify_field16_annihilators.py
  for name in verify_terminal_pencils verify_field16_sections verify_output_flag_ceiling; do
    "${CXX:-c++}" -O3 -std=c++20 "$name.cpp" -o "$tmp/$name"
    "$tmp/$name"
  done
fi
if [[ ${1:-} == --finite-only ]]; then exit 0; fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
export LEAN_PATH="$tmp"
for name in eight-input-lifts/vendor/Flatten eight-input-lifts/Witness eight-input-lifts/FieldProjection; do
  lean -o "$tmp/${name##*/}.olean" "$name.lean"
done
lean -o "$tmp/OutputFlag.olean" terminal-flags/OutputFlag.lean | tee "$tmp/report"
diff -u terminal-flags/axioms.txt "$tmp/report"
