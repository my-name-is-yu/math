#!/usr/bin/env bash
# Replay the finite certificates and the Lean truth-table declarations.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
unset PYTHONOPTIMIZE
case "${1:-}" in
  ""|--python-only) ;;
  *) echo "Usage: $0 [--python-only]" >&2; exit 2 ;;
esac
(( $# <= 1 )) || exit 2
python3 -B verify.py
python3 -B verify_projections.py
if [[ ${1:-} == --python-only ]]; then exit 0; fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
output=$(lean Witness.lean)
printf '%s\n' "$output"
for name in both_compute same_nonzero_high; do
  grep -Fxq "'FourOutputGap.$name' depends on axioms: [propext]" <<< "$output"
done
