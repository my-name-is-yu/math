#!/usr/bin/env bash
# Check all release claims with the independent Python verifiers and Lean.
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
if [[ ${1:-} == --python-only ]]; then
  python3 -B verify.py
  python3 -B audit_affine_products.py
  exit 0
elif (( $# != 0 )); then
  echo "Usage: $0 [--python-only]" >&2
  exit 2
fi
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
python3 -B verify.py
python3 -B audit_affine_products.py
output=$(lean GapWitness.lean)
printf '%s\n' "$output"
for name in six_computes seven_computes high_projections; do
  grep -Fqx "'QuadraticTransferGap.$name' depends on axioms: [propext]" <<< "$output"
done
test "$(grep -c 'depends on axioms' <<< "$output")" -eq 3
