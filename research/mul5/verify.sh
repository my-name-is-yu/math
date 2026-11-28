#!/usr/bin/env bash
# Replay the released C and L claims. --full also runs research diagnostics
# and checks the upstream Mul4 proof. Global synthesis is outside these profiles.
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
source_dir=$PWD

profile=${1:---core}
case "$profile" in
  --core|--full|--python-only) ;;
  *) echo "Usage: $0 [--core|--full|--python-only]" >&2; exit 2 ;;
esac
jobs=${MUL5_JOBS:-2}
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
timed() {
  local started=$SECONDS
  printf '\n$'
  printf ' %q' "$@"
  printf '\n'
  "$@" || return "$?"
  printf 'Elapsed %ds\n' "$((SECONDS - started))"
}

timed python3 -B verify_certificates.py
timed python3 -B verify_field_multiplication.py
timed python3 -B verify_field32_code.py
timed python3 -B verify_field_terminal.py
timed python3 -B audit/verify_terminal_sets.py
timed "${CXX:-c++}" -O3 -std=c++20 verify_terminal_pencils.cpp -o "$scratch/terminal-pencils"
timed "$scratch/terminal-pencils"
timed "${CXX:-c++}" -O3 -std=c++20 verify_field16_sections.cpp -o "$scratch/field-sections"
timed "$scratch/field-sections"
timed python3 -B verify_field16_annihilators.py
timed python3 -B verify_matrix_slices.py
timed python3 -B projections/verify.py
timed python3 -B audit/audit_effective.py
timed python3 -B audit/audit_feedback.py
timed python3 -B check_mul_circuit.py
timed python3 -B verify_small_quadratic.py
timed python3 -B verify_hyperplane_drop.py
timed python3 -B verify_restrictions.py
timed python3 -B verify_quadratic_budget.py
timed "${CXX:-c++}" -O3 -std=c++20 -o "$scratch/small-four-and" verify_small_four_and.cpp
for n in 4 5 6; do
  timed "$scratch/small-four-and" "$n"
done
if [[ "$profile" == --python-only ]]; then
  timed ./rank-one-budget/verify.sh --finite-only
  timed ./eight-input-lifts/verify.sh --finite-only
  timed ./seven-input-lifts/verify.sh --finite-only
  timed ./triple-transfer/verify.sh --finite-only
  timed ./four-output-gap/verify.sh --python-only
  timed ./transfer-gap/verify.sh --python-only
  exit 0
fi

timed ./rank-one-budget/verify.sh
timed ./eight-input-lifts/verify.sh
timed ./seven-input-lifts/verify.sh
timed ./triple-transfer/verify.sh
timed ./four-output-gap/verify.sh
timed ./transfer-gap/verify.sh
if [[ "$profile" == --full ]]; then
  timed ./field-code/verify.sh
  timed "$scratch/small-four-and" 6 --five-early
  timed python3 -B verify_morse.py
  timed python3 -B verify_pstar_suffix.py
  timed python3 -B verify_pstar_first_two_restrictions.py
  timed python3 -B verify_pstar_histories.py --all-orbits --jobs "$jobs"
  timed python3 -B verify_pstar_return.py
  timed python3 -B verify_pstar_high_feedback.py
  timed python3 -B verify_pstar_cubic_family.py --jobs "$jobs"
  timed python3 -B verify_pstar_first_jet.py --jobs "$jobs"
  timed python3 -B verify_pstar_quadratic_first.py
  timed python3 -B verify_two_high.py --all-escapes --jobs "$jobs"
  timed python3 -B verify_singleton_defects.py --all-populated --jobs "$jobs"
  timed python3 -B check_one_high_replacement.py
fi

morse=68dede67a4fdc23325bb0a6ecafb084777d4cefe
upstream=${MUL5_UPSTREAM:-"$scratch/morse"}
if [[ ! -d "$upstream" ]]; then
  git init -q "$upstream"
  git -C "$upstream" fetch --depth=1 https://github.com/GregoryMorse/unrestricted-boolean-mul.git "$morse"
  git -C "$upstream" checkout --detach FETCH_HEAD
fi
cd -- "$upstream"
[[ $(git rev-parse HEAD) == "$morse" ]]
sha256sum --check "$source_dir/upstream.sha256"
git diff --cached --quiet
test -z "$(git ls-files --others --exclude-standard)"
if git diff --quiet; then
  git apply --unidiff-zero "$source_dir/lean-4.35-compat.patch"
else
  git apply --reverse --check --unidiff-zero "$source_dir/lean-4.35-compat.patch"
  [[ $(git diff --name-only) == UnrestrictedBooleanMul/CircuitPruning.lean ]]
  # Check the whole changed file, including the absence of any additional edits.
  git show "$morse:UnrestrictedBooleanMul/CircuitPruning.lean" |
    sed 's/^private theorem Circuit.oldPrefix_le_erasedPrefix/theorem Circuit.oldPrefix_le_erasedPrefix/' |
    cmp - UnrestrictedBooleanMul/CircuitPruning.lean
fi
lean --version | tee "$scratch/lean-version"
grep -Fq '470d5ce1400764999581fd26d5d72b00d990b0f4' "$scratch/lean-version"

if [[ ${MUL5_SKIP_CACHE:-0} != 1 ]]; then
  mapfile -t imports < <(awk '/^(public |meta )*import Mathlib/ {print $NF}' \
    $(git ls-files 'UnrestrictedBooleanMul/*.lean') \
    "$source_dir"/*.lean | sort -u)
  timed lake exe cache get "${imports[@]}"
fi
timed lake build +UnrestrictedBooleanMul.N5.Upper +UnrestrictedBooleanMul.N3 \
  +UnrestrictedBooleanMul.CircuitPruning +UnrestrictedBooleanMul.N5.QuadraticSpace \
  +UnrestrictedBooleanMul.N4.SemanticQuadratic +UnrestrictedBooleanMul.N4.Flag \
  +UnrestrictedBooleanMul.N4.Degree
timed lake env leanchecker UnrestrictedBooleanMul.N5.Upper

local_build="$scratch/local"
mkdir -- "$local_build"
# Retain only the upstream product alternative and its algebraic proof.
# The deleted import is needed only in the omitted triangular section.
git show "$morse:UnrestrictedBooleanMul/N5/QuadraticFlattening.lean" |
  sed -e '/^\/-! ## Triangular prefix flattening -\//,$d' \
      -e 's/^public import UnrestrictedBooleanMul.N5.Prefix$/public import UnrestrictedBooleanMul.N5.QuadraticSpace/' \
      > "$local_build/Mul5ProductAlternative.lean"
cat >> "$local_build/Mul5ProductAlternative.lean" <<'LEAN'
end
end N5
end UnrestrictedBooleanMul

#print axioms UnrestrictedBooleanMul.N5.quadratic_product_projection_alternative_ten
LEAN
compile() {
  local input=$1 name
  name=$(basename -- "$input" .lean)
  if [[ "$input" != "$local_build/$name.lean" ]]; then
    cp -- "$input" "$local_build/$name.lean"
  fi
  timed lake env bash -c '
    export LEAN_PATH="$LEAN_PATH:$1"
    lean --root="$1" -o "$1/$2.olean" "$3"
  ' bash "$local_build" "$name" "$local_build/$name.lean" | tee -a "$scratch/axioms.log"
}
compile "$local_build/Mul5ProductAlternative.lean"
for name in Slack AffineRestriction TwoHighEscape Mul5Ledger Mul5RestrictionReduction \
  QuadraticPrefixProjection TransferFirstGate QuadraticWeight QuadraticCodes FiberWeight TransferSchedule \
  RankOneTransfer GapLowerCertificate GapCircuitLower GapCircuitExact; do
  compile "$source_dir/$name.lean"
done
compile "$source_dir/UpstreamAxioms.lean"
if [[ "$profile" == --full ]]; then
  timed lake build +UnrestrictedBooleanMul.N4.Main +UnrestrictedBooleanMul.N5.PrefixState
  compile "$source_dir/UpstreamCapacity.lean"
  compile "$source_dir/Mul5Range.lean"
fi
python3 -B "$source_dir/check_axioms.py" "$scratch/axioms.log" "$profile"
