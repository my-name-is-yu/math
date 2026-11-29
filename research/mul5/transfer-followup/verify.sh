#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--finite-only) ;;
  *) echo "usage: $0 [--finite-only]" >&2; exit 2 ;;
esac
unset PYTHONOPTIMIZE
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 -B verify_witness.py
"${CXX:-c++}" -std=c++17 -O2 verify_local_products.cpp -o "$tmp/local-products"
"$tmp/local-products"
python3 -B direct/verify_direct_sum.py
python3 -B direct/verify_five_pair_cover.py
for source in direct/local_census.cpp direct/verify_local_ambients.cpp direct/check_cross_three.cpp direct/audit_cross_three.cpp direct/verify_pencils.cpp eight/eight_syzygies.cpp; do
  "${CXX:-c++}" -O3 -std=c++20 "$source" -o "$tmp/check"
  "$tmp/check"
done
"${CXX:-c++}" -O3 -std=c++20 direct/audit_pencils.cpp -o "$tmp/audit-pencils"
"$tmp/audit-pencils" direct/pencil_automorphisms.txt
python3 -B eight/syzygy.py
python3 -B shifts/verify_shifts.py
python3 -B shifts/verify_shift_subsets.py
(cd shifts/original && python3 -B verify.py)
python3 -B eight/verify_three_shift_core.py
python3 -B eight/verify_private_pairs.py ../triple-transfer/circuits.jsonl eight/private-pairs.jsonl
python3 -B mul5/affine_prefix.py
python3 -B mul5/audit_affine_prefix.py
python3 -B mul5/audit_four_translates.py
if [[ "${1:-}" != --finite-only ]]; then
  lean -DwarningAsError=true -o "$tmp/PrivatePair.olean" direct/kernel/PrivatePair.lean
  LEAN_PATH="$tmp" lean -DwarningAsError=true direct/kernel/G5Blocks.lean
  lean -DwarningAsError=true direct/GatePurity.lean
fi
