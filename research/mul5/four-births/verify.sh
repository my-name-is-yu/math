#!/usr/bin/env bash
# Replay the concrete closure and target census, then the four-cell rigidity theorem.
# The reduction from arbitrary circuits to four pairwise-uniform births is a written proof.
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
case "${1:-}" in ""|--finite-only) ;; *) exit 2 ;; esac
(( $# <= 1 ))
python3 -B verify.py
python3 -B verify_prefix.py
if [[ ${1:-} == --finite-only ]]; then exit 0; fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
lean FourCells.lean | tee "$log"
grep ' depends on axioms:' "$log" > "$log.actual"
trap 'rm -f -- "$log" "$log.actual"' EXIT
diff -u axioms.txt "$log.actual"
