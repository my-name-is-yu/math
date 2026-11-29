#!/usr/bin/env bash
# Reproduce the claim checks, including kernel checks and independent DRAT checks.
# The rank checks include replay of the pinned Wang certificate.
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONHASHSEED=0
export LC_ALL=C
begin=$SECONDS

if [[ -n ${VERIFY_PYTHON:-} ]]; then
  py=$VERIFY_PYTHON
else
  python3 -m venv "$work/venv"
  py="$work/venv/bin/python"
  "$py" -m pip install --disable-pip-version-check -r requirements-verify.txt
fi
"$py" -B - <<'PY'
from importlib.metadata import version
if not __debug__:
    raise SystemExit("Run the Python verifier with assertions enabled.")
assert version("python-sat") == "1.8.dev24"
assert version("six") == "1.17.0"
PY

if [[ -n ${LEAN_BIN:-} ]]; then
  lean=$LEAN_BIN
else
  case "$(uname -sm)" in
    "Linux x86_64")
      package=lean-4.19.0-linux
      lean_sha=6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe ;;
    "Linux aarch64")
      package=lean-4.19.0-linux_aarch64
      lean_sha=f19136d56bc3a5dc9af21edc88e64256c192d3f42c3e872dbeb30e392d7ad206 ;;
    *)
      echo 'Set LEAN_BIN to the pinned Lean executable for this platform.' >&2
      exit 1 ;;
  esac
  lean="$work/$package/bin/lean"
  curl --fail --location --silent --show-error --retry 2 \
    "https://github.com/leanprover/lean4/releases/download/v4.19.0/$package.tar.zst" \
    -o "$work/lean.tar.zst"
  printf '%s  %s\n' "$lean_sha" "$work/lean.tar.zst" | sha256sum -c -
  tar --zstd -xf "$work/lean.tar.zst" -C "$work"
fi
[[ $("$lean" --githash) == 6caaee842e9495688c1567e78c0e68dbb96942aa ]]
if [[ -n ${DRAT_TRIM:-} ]]; then
  drat=$DRAT_TRIM
else
  drat="$work/drat-trim"
  drat_commit=2e3b2dc0ecf938addbd779d42877b6ed69d9a985
  curl --fail --location --silent --show-error --retry 2 \
    "https://raw.githubusercontent.com/marijnheule/drat-trim/$drat_commit/drat-trim.c" -o "$work/drat-trim.c"
  printf '%s  %s\n' d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee "$work/drat-trim.c" | sha256sum -c -
  gcc -D_GNU_SOURCE -std=c99 -O2 "$work/drat-trim.c" -o "$drat"
fi

printf '\n== Lean kernel ==\n'
mkdir "$work/olean"
export LEAN_PATH="$work/olean"
for module in Correctness BlockAlgebra XorNet BlockCircuit Recurrences ReducedRecurrences JetRecurrence Rank6Last RankExchange RankTransfer MarkedRestriction ResidualSeven; do
  "$lean" -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "./$module.lean" | tee "$work/$module.out"
done
LC_ALL=C sort "$work"/*.out > "$work/axioms.txt"
diff -u lean-axioms.txt "$work/axioms.txt"
printf 'Lean elapsed: %s seconds\n' "$((SECONDS-begin))"

printf '\n== Coefficients and gate counts ==\n'
start=$SECONDS
"$py" -B crt_seed.py 7 > "$work/crt7.txt"
"$py" -B jet_seed7.py > "$work/jets7.txt"
cmp fixtures/p7-jets-r22.txt "$work/jets7.txt"
"$py" -B verify.py --self-test "$work/crt7.txt" "$work/jets7.txt"
"$py" -B jet_seed8.py --inventory
"$py" -B jet_seed8.py > "$work/jets8.txt"
cmp fixtures/p8-jets-r26.txt "$work/jets8.txt"
"$py" -B verify.py --self-test "$work/jets8.txt"
"$py" -B crt_seed.py 8 > "$work/crt8.txt"
"$py" -B verify.py --self-test fixtures/p5-r13.txt nist6.txt nist7.txt nist8.txt "$work/crt8.txt"
"$py" -B verify_rank5.py
"$py" -B minimum_word_cases.py 6
"$py" -B verify_normalization.py
"$py" -B verify_marked_classes.py
for n in 6 7 8; do
  "$py" -B verify_block.py "nist$n.txt" "circuits/nist$n-T.xor" "circuits/nist$n-T.xor" \
    "circuits/nist$n-R.xor" "circuits/nist$n-E.xor" 1 2 3 5 7
  "$py" -B verify_block.py "nist$n.txt" "circuits/nist$n-T.xor" "circuits/nist$n-T.xor" \
    "circuits/reduced$n-R.xor" "circuits/reduced$n-E.xor" 1 2 3 5 7
done
"$py" -B verify_block.py "$work/crt8.txt" circuits/crt8-T.xor circuits/crt8-T.xor \
  circuits/crt8-R.xor circuits/crt8-E.xor 1 2 3 5 7
"$py" -B verify_block.py "$work/jets8.txt" circuits/jet8-T.xor circuits/jet8-T.xor \
  circuits/jet8-R.xor circuits/jet8-E.xor 1 2 3 5 7
"$py" -B gate_bounds.py --output "$work/gates.csv"
cmp "$work/gates.csv" gates_to_512.csv
if [[ -n ${YALE_ARCHIVE:-} ]]; then
  yale=$YALE_ARCHIVE
else
  yale="$work/BinPolMult.tar.gz"
  curl --fail --location --silent --show-error --retry 2 \
    https://www.cs.yale.edu/homes/peralta/CircuitStuff/BinPolMult.tar.gz -o "$yale"
fi
"$py" -B verify_published_blocks.py "$yale"
printf 'Coefficient and gate checks: %s seconds\n' "$((SECONDS-start))"

printf '\n== SAT proof certificates ==\n'
start=$SECONDS
check_drat() {
  local cnf=$1 proof=$2 status=0
  test -s "$proof"
  # drat-trim exits with status 1 for a trivial UNSAT certified by unit propagation.
  "$drat" "$cnf" "$proof" -w >"$work/drat.log" || status=$?
  ((status <= 1))
  grep -q 's VERIFIED$' "$work/drat.log"
  printf 'VERIFIED %s\n' "$(basename "$proof")"
}
"$py" -B crt_sat.py 8 25 --encode-only --dimacs "$work/local.cnf"
check_drat "$work/local.cnf" proofs/crt8-local-r25.drat
for i in 0 1 2; do
  for ((j=i+1;j<=5;j++)); do
    fixed=()
    for k in 0 1 2 3 4 5; do
      if ((k!=i && k!=j)); then fixed+=(--fixed "$k"); fi
    done
    prefix="$work/crt8-$i-$j"
    "$py" -B crt_sat.py 8 25 --mix "$i" "$j" "${fixed[@]}" \
      --conflicts 300000 --dimacs "$prefix.cnf" --proof "$prefix.drat" | tee "$prefix.log"
    grep -q ' mode=UNSAT ' "$prefix.log"
    check_drat "$prefix.cnf" "$prefix.drat"
  done
done
six_pool=(--mix 0 1 --fixed 2 --fixed 3 --fixed 4)
"$py" -B crt_sat.py 6 17 "${six_pool[@]}" --conflicts 300000 --dimacs "$work/crt6-17.cnf" --proof "$work/crt6-17.drat"
check_drat "$work/crt6-17.cnf" "$work/crt6-17.drat"
"$py" -B crt_sat.py 6 18 "${six_pool[@]}" --output "$work/crt6-18.txt"
"$py" -B verify.py --self-test "$work/crt6-18.txt"
"$py" -B linear_exact_sat.py nist8.txt 23 --dimacs "$work/t8-23.cnf" --proof "$work/t8-23.drat"
check_drat "$work/t8-23.cnf" "$work/t8-23.drat"
"$py" -B linear_exact_sat.py nist8.txt 24 --output "$work/t8-24.xor"
"$py" -B linear_circuit.py nist8.txt left --check "$work/t8-24.xor"
"$py" -B linear_exact_sat.py nist8.txt 27 --matrix R --transpose --dimacs "$work/rt8-27.cnf" --proof "$work/rt8-27.drat"
check_drat "$work/rt8-27.cnf" "$work/rt8-27.drat"
"$py" -B linear_exact_sat.py nist8.txt 38 --matrix E --transpose --dimacs "$work/et8-38.cnf" --proof "$work/et8-38.drat"
check_drat "$work/et8-38.cnf" "$work/et8-38.drat"
"$py" -B bilinear_sat.py 3 5 --dimacs "$work/p3-5.cnf" --proof "$work/p3-5.drat"
check_drat "$work/p3-5.cnf" "$work/p3-5.drat"
"$py" -B bilinear_sat.py 3 6 --output "$work/p3-6.txt"
"$py" -B verify.py --self-test "$work/p3-6.txt"
"$py" -B bilinear_sat.py 3 6 --mark-product 3 5 --output "$work/p3-marked.txt"
"$py" -B verify.py --self-test "$work/p3-marked.txt"
"$py" -B bilinear_sat.py 3 6 --mark-product 1 2 --conflicts 50000 --dimacs "$work/p3-mark.cnf" --proof "$work/p3-mark.drat"
check_drat "$work/p3-mark.cnf" "$work/p3-mark.drat"
"$py" -B quotient_sat.py 3 5 --dimacs "$work/qp3-5.cnf" --proof "$work/qp3-5.drat"
check_drat "$work/qp3-5.cnf" "$work/qp3-5.drat"
"$py" -B quotient_sat.py 3 6 --output "$work/qp3-6.txt"
"$py" -B verify.py --self-test "$work/qp3-6.txt"
printf 'SAT proof checks: %s seconds\n' "$((SECONDS-start))"

printf '\n== Six-term rank certificate ==\n'
start=$SECONDS
sha256sum -c proofs/wang/SHA256SUMS
g++ -std=c++20 -Wall -Wextra -pedantic -O3 -march=native verify_profiles.cpp -o "$work/profiles"
"$py" -B verify_wang_p6.py proofs/wang/cert_full_q02_n06.pb.txt proofs/wang/cert_full_q02_n06.btp --self-test
"$py" -B verify_rank6.py "$work/profiles" --survivors "$work/survivors.txt"
"$py" -B profile_pair_sat.py "$work/survivors.txt" "$work/pairs"
pair_proofs=("$work/pairs/"*.drat)
[[ ${#pair_proofs[@]} -eq 2 ]]
for proof in "${pair_proofs[@]}"; do
  check_drat "${proof%.drat}.cnf" "$proof"
done
"$py" -B verify_rank7.py proofs/rank7-restrictions.txt --self-test
g++ -std=c++20 -O3 -march=native rank7_quotient.cpp -o "$work/quotient"
"$py" -B verify_rect67.py "$work/quotient" "$work/profiles"
g++ -std=c++20 -O3 -march=native verify_rank7_sets.cpp -o "$work/sets"
"$py" -B verify_rank7_sums.py "$work/quotient" --set-checker "$work/sets" --check-escape-capacities
g++ -std=c++20 -O3 rank_span.cpp -o "$work/profile-span"
g++ -std=c++20 -Wall -Wextra -pedantic -O3 verify_rank_span.cpp -o "$work/span"
g++ -std=c++20 -Wall -Wextra -pedantic -O3 verify_four_shared.cpp -o "$work/shared"
"$py" -B verify_residuals.py "$work/profile-span" "$work/shared" "$work/span" "$work/crt7.txt"
"$py" -B verify_four_shared.py "$work/shared" "$work/span"
g++ -std=c++20 -Wall -Wextra -pedantic -O3 symmetric_crt_sections.cpp -o "$work/symmetric-sections"
"$py" -B verify_symmetric_sections.py "$work/symmetric-sections" "$work/span"
"$py" -B verify_local_inputs.py "$work/span"
"$py" -B outside_pairs.py "$work/profile-span" --save "$work"
for layout in 223 331; do
  cmp "$work/p8-two-outside-$layout.txt" "fixtures/p8-two-outside-$layout.txt"
done
"$py" -B verify.py --self-test fixtures/p8-two-outside-223.txt fixtures/p8-two-outside-331.txt
"$py" -B verify_outside_pairs.py "$work/span"
"$py" -B verify_rank7_pairs.py "$work/profile-span"
"$py" -B verify_rank7_marked.py "$work/profile-span"
"$py" -B profile_cuts.py derive "$work/quotient" > "$work/generated-profile-cuts.txt"
cmp "$work/generated-profile-cuts.txt" proofs/rank7-profile-cuts.txt
"$py" -B verify_profile_cuts.py "$work/profile-span"
"$py" -B verify_local_escapes.py
"$py" -B verify_input_comparisons.py
"$py" -B right_separator_sat.py --cnf "$work/right-choices.cnf" --proof "$work/right-choices.drat"
check_drat "$work/right-choices.cnf" "$work/right-choices.drat"
"$py" -B verify_rank7_flats.py
"$py" -B transfer_rank_bounds.py
printf 'Rank certificates: %s seconds\n' "$((SECONDS-start))"

printf '\n== Independent finite span checks ==\n'
start=$SECONDS
check_span() {
  local rows=$1 label=$2
  "$work/span" > "$work/$label.span"
  test "$(wc -l < "$work/$label.span")" -eq "$rows"
  if grep -v ' EXCLUDED ' "$work/$label.span"; then exit 1; fi
  awk -v label="$label" '{split($3,a,"="); leaves+=a[2]}
    END {printf "%s: %d cases, %.0f leaves\n",label,NR,leaves}' "$work/$label.span"
}
"$py" -B rank_span_cases.py crt 8 25 | check_span 3 crt8
"$py" -B rank_span_cases.py symmetric 6 16 | check_span 1 symmetric6
"$py" -B rank_span_cases.py wedge 6 16 | check_span 651 wedge6
"$py" -B asymmetric_cases.py pair 6 16 | check_span 211575 pair6
"$py" -B asymmetric_cases.py pencil 6 16 | check_span 195300 pencil6
"$py" -B verify_extensions.py nist6.txt nist7.txt nist8.txt "$work/crt8.txt"
"$py" -B verify_symmetric2.py nist6.txt nist7.txt nist8.txt "$work/crt8.txt"
"$py" -B extensions2.py nist6.txt nist7.txt nist8.txt "$work/crt8.txt" --independent --exact
printf 'Finite span checks: %s seconds\n' "$((SECONDS-start))"
printf '\n== Independent reconstruction of the general rank exclusions ==\n'
start=$SECONDS
VERIFY_PYTHON="$py" ./independent/run.sh
printf 'Independent reconstruction: %s seconds\n' "$((SECONDS-start))"
printf '\nAll checks passed in %s seconds.\n' "$((SECONDS-begin))"
