# Verification levels

Run `./research/mul5/four-births/verify.sh` from the root on Lean 4.35.0-rc3, compiler commit `470d5ce1400764999581fd26d5d72b00d990b0f4`. The bundled Std is the only Lean dependency for these three declarations. The command checks the exact axiom output. The finite-only checks take about three seconds.

| Level | Claim and coverage | Evidence |
| --- | --- | --- |
| L | On a universe of size 16m, sixteen distances of at least 6m between the cells of two four-valued observations force every joint count to equal m. | `Mul5.FourCells.joint_uniform` takes the cell counts and the distance inequalities. |
| L/C | The 5 by 5 convolution Hankel matrix has binary rank two for twelve of its 512 words. The 66 unordered pair sums are distinct. | `Mul5.FourCells.hankel_census`, `Mul5.FourCells.distinct_differences`. The Python checker instead builds the full ten-variable polar matrices from truth tables. |
| C | The twelve words admit two triangular direction planes and zero affinely independent four-vertex configurations with all six edges in the set. | `python3 -B verify.py` from this directory. |
| C | The specified five-gate prefix has four cubic births, target dimension three and a singleton decomposable defect. Its fixed ambient space admits zero independent next gates. | Same command. All 1,024 truth entries and all 32,768 left operands modulo constants. Independent review repeated the image ranks using ANF monomial multiplication. |
| C | Of 174,251 decomposable forms, 169,667 survive three rational slices modulo the three-site span. For each survivor every independent pair in its specified prefix capacity has nonzero exterior product. | `python3 -B verify_prefix.py`, about one second. An independent reviewer obtained the same counts with a separate program. |
| P | An eleven-gate rank-one multiplier must contain four pairwise uniform birth partitions. A common quartic term is impossible. | The chronology and the identification of the sixteen corrected polar forms with the two operand spans are written reductions. The budget, strict weight bound and flat lower bound are L in the companion packages. |
| P | A circuit of high rank one whose first birth has dependent quadratic operand parts transfers at the same cost. | The light-anchor choice by affine character correlation and adaptation of the flat simulation have a written proof. |
| P | Eleven ANDs and high rank one are excluded for non-effective defects, including defects without decomposable representatives. Combining with the earlier effective-class proof excludes rank one. | The exterior calculation is C. The three rational Mul₄ restrictions use the built upstream general Mul₄ lower bound. The effective-class reduction is the separately recorded aggregate P2 claim. No kernel-checked theorem presently states the complete rank-one exclusion. |

The L declarations print the following.

```text
'Mul5.FourCells.joint_uniform' depends on axioms: [propext, Quot.sound]
'Mul5.FourCells.hankel_census' depends on axioms: [propext]
'Mul5.FourCells.distinct_differences' depends on axioms: [propext]
```

The quartic obstruction, dependent-factor transfer and exact prefix verifier need no Morse theorem. Applying the rational slices requires the built `UnrestrictedBooleanMul.N4.mul_four_lower` and the local restriction ledger. TightCircuit and TightSuffix are not premises. Rank two is outside the four-partition argument. The live general bound remains 11 through 13 inclusive. [Fixed upstream revision](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe)
