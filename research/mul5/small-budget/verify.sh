#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

python3 -B verify_census.py
python3 -B upper_check.py
python3 -B verify_five_coordinate_radius.py
python3 -B verify_return_profiles.py
python3 -B constructions/verify_charts.py
python3 -B constructions/verify_seven_profiles.py
python3 -B constructions/nesting_verify.py
python3 -B constructions/feedback_verify.py
python3 -B constructions/feedback_seven_audit.py
python3 -B constructions/verify_eight.py
python3 -B constructions/verify_eight_covers.py
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
"${CXX:-c++}" -O3 -std=c++20 constructions/verify_eight_barrier.cpp -o "$scratch/eight-barrier"
"$scratch/eight-barrier"
"${CXX:-c++}" -O2 -std=c++20 constructions/feedback_seven.cpp -o "$scratch/seven-births"
"$scratch/seven-births"
