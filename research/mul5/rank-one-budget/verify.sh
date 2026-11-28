#!/usr/bin/env bash
# Check the concrete sharp case, then the dimension-independent theorem and every printed axiom.
# --finite-only replays the certificate without testing the Lean proof.
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
case "${1:-}" in ""|--finite-only) ;; *) exit 2 ;; esac
(( $# <= 1 )) || exit 2
time python3 -B check_counts.py
time python3 -B transfer-gap/verify.py
if [[ ${1:-} == --finite-only ]]; then exit 0; fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
for module in vendor/Flatten WeightBudget RankOneBudget; do
  time lean -o "$build/${module##*/}.olean" "$module.lean" | tee -a "$build/log"
done
grep ' depends on axioms:' "$build/log" > "$build/actual"
diff -u axioms.txt "$build/actual"
