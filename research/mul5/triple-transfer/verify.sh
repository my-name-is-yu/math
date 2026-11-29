#!/usr/bin/env bash
# Verify the exact finite counts and the uniform Boolean rewrite; no synthesis.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
unset PYTHONOPTIMIZE
case "${1:-}" in
  ""|--finite-only) ;;
  *) echo "Usage: $0 [--finite-only]" >&2; exit 2 ;;
esac
(( $# <= 1 )) || exit 2
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
"${CXX:-c++}" -O3 -std=c++20 lower.cpp -o "$scratch/check-lower"
python3 -B verify.py "$scratch/check-lower"
if [[ ${1:-} == --finite-only ]]; then exit 0; fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
axioms=$(lean TwoDirections.lean)
printf '%s\n' "$axioms"
grep -Fxq "'TripleTransfer.two_direction_rewrite' does not depend on any axioms" <<< "$axioms"
