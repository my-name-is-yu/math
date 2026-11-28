#!/usr/bin/env python3
"""Check the exact theorem list and axioms reported by the pinned Lean build."""

from pathlib import Path
import re
import sys


ROOT = "UnrestrictedBooleanMul."
LOCAL = ROOT + "LocalMul5."
N5 = ROOT + "N5."
TRANSFER = ROOT + "LocalTransfer."
FIBER = ROOT + "RankOneFiber."
GAP = ROOT + "RankOneGapCertificate."
CORE = {
    ROOT + "mc_mul_three",
    ROOT + "Circuit.quotientRank_add_outputRank_le",
    ROOT + "Circuit.gate_bound_of_affine_restriction",
    ROOT + "two_high_escape_sum",
    ROOT + "Circuit.quadratic_of_one_spare_no_affine_product",
    ROOT + "quadratic_transfer_one_spare",
    ROOT + "N4.QuadraticCode.factor_of_weight_lt_three_eighths",
    TRANSFER + "factor_of_weight_lt_three_eighths",
    TRANSFER + "quadratic_schedule",
    TRANSFER + "transfer_with_light_high",
    TRANSFER + "flatten_quadratic_circuit",
    *(GAP + name for name in (
        "every_wedge_allowed",
        "certificate_no_three_codes",
        "total_code_determine_core",
        "at_most_two_signatures",
        "core_zero_of_zero_key",
        "no_six_affine_products",
        "no_six_quadratic_circuit",
        "no_five_unrestricted_circuit",
        "mc_gapTarget",
        "gapTarget_quadratic_exact",
    )),
    *(FIBER + name for name in (
        "exists_light_correction",
        "exists_light_correction_high_use",
        "recover_with_light_high",
        "recover_high_use_from_balanced_partition",
    )),
    N5 + "five_formula",
    N5 + "five_computes",
    N5 + "mul_five_upper",
    N5 + "quadratic_product_projection_alternative_ten",
    *(LOCAL + name for name in (
        "final_excess",
        "eleven_after_quadratic_defect_one",
        "quadratic_prefix_contained",
        "mul_five_ge_eleven_of_mul_four_ge_nine",
        "tight_minimum_range_of_four",
    )),
}
FULL = {
    N5 + "capacity_obstruction",
    N5 + "no_twelve_decomposable_span",
    N5 + "no_all_quadratic_circuit_le_twelve",
    ROOT + "N4.mul_four_lower",
    ROOT + "N4.mc_mul_four",
    LOCAL + "mul_five_ge_eleven",
    LOCAL + "tight_minimum_range",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    log = Path(sys.argv[1]).read_text()
    expected = CORE | (FULL if sys.argv[2] == "--full" else set())
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        if name in found:
            raise SystemExit(f"Duplicate axiom audit for {name}")
        found[name] = set() if not body else {item.strip() for item in body.split(",")}
    if set(found) != expected:
        raise SystemExit(f"Missing {sorted(expected - set(found))}; unexpected {sorted(set(found) - expected)}")
    if invalid := {name: sorted(axioms - AXIOMS) for name, axioms in found.items() if axioms - AXIOMS}:
        raise SystemExit(f"Unexpected axioms: {invalid}")
    print(f"Axiom audit complete for {len(found)} declarations")


if __name__ == "__main__":
    main()
