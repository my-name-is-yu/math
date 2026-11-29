#!/usr/bin/env bash
# Reconstruct the unrestricted small-rank proof from the public data.
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
py=${VERIFY_PYTHON:-python3}
cxx=${CXX:-c++}
"$py" -B independent/five.py
"$py" -B independent/symmetry.py
"$py" -B independent/wang.py --output "$tmp/six-bounds.tsv"
"$cxx" -O3 -std=c++20 independent/six.cpp -o "$tmp/profiles"
"$py" -B independent/six.py "$tmp/six-bounds.tsv" "$tmp/profiles"
"$cxx" -O3 -std=c++20 independent/flats.cpp -o "$tmp/flats"
"$tmp/flats" proofs/rect67-quotients.txt proofs/rank7-sum-restrictions.txt
"$py" -B independent/seven_bounds.py "$tmp/seven-bounds"
"$py" -B independent/rect.py "$tmp/profiles"
"$cxx" -O3 -std=c++20 independent/seven_sets.cpp -o "$tmp/sets"
"$tmp/sets" < "$tmp/seven-bounds"
