#!/usr/bin/env bash
# Build the physical circuit lower bound, including the completeness of every finite reduction.
# The run uses only bundled sources and the pinned Lean toolchain. It does not check arbitrary high-rank circuits.
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
source_dir=$PWD
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
lean --version | grep -F '470d5ce1400764999581fd26d5d72b00d990b0f4'
python3 -B generate_checks.py "$dir"
cp ./*.lean ../rank-one-budget/vendor/Flatten.lean ../rank-one-budget/{WeightBudget,RankOneBudget}.lean "$dir"
cd -- "$dir"
export LEAN_PATH="$dir"
build() {
  local name=${1%.lean}
  lean -o "$name.olean" "$name.lean" | tee -a kernel.log
}
for name in Matrix Bridge; do build "$name"; done
for d in 4 3 2 1 0; do
  for name in Front"${d}"_*.lean; do build "$name"; done
done
for name in CodeEnd Flatten WeightBudget RankOneBudget Output RadicalFree Field; do build "$name"; done
for name in Rank[0-7].lean; do build "$name"; done
build FieldEnd
build Audit
python3 -B "$source_dir/check_axioms.py" kernel.log "$source_dir/axioms.txt"
python3 -B "$source_dir/../verify_field32_code.py"
