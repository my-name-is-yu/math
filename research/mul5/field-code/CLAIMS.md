# Claims and verification

Run `./research/mul5/field-code/verify.sh`. L denotes an actual theorem checked by the pinned Lean kernel. C denotes a finite certificate independently reproducible from the supplied data. The build has no mathematical dependency on Morse, a solver, native evaluation or human-supplied counts. It imports the MIT-licensed rank-one package and the Lean 4.35.0-rc3 standard library. The 13-product table is separately attributed to Morse.

| Level | Statement | Declaration or command |
| --- | --- | --- |
| L | No list of twelve columns in the five-dimensional binary space gives all 31 words weight at least five. | `FieldCode.no_code`. The five pivot operations apply to arbitrary columns, including repetitions and zeros. The sorted column-prefix counts are 1, 4, 13, 40, 104 and 0. |
| L | Physical flat circuits give readout codes. Each scalar component has an affine-product circuit of size at most the weight of its word in the same code. | `FieldCode.output_code`. |
| L | Any flat circuit of size at most four on ten variables has a common nonzero constant-derivative direction for all of its available readouts. | `FieldCode.four_radical`. A collision among at most eight factor values on 1,024 points yields that direction. |
| L | If each of a five-output map's nonzero components requires at least five affine products, every flat circuit computing the map needs at least thirteen. | `FieldCode.Field.pencil_bound`, in arbitrary input dimension. |
| L | All 31 components of the field product require at least five affine products. Each field output is a free XOR of the nine polynomial outputs and the nine outputs are quadratic. | `FieldCode.Field.scalar_lower`, `field_from_polynomial`, `poly_quad`. Every nonzero direction is tested against an explicit nonconstant derivative witness. |
| L | Both maps require at least thirteen ANDs if every intermediate wire has degree at most two. For the polynomial product in a nonzero rank-one history, k+b≥15. | `FieldCode.Field.field_quadratic_lower`, `polynomial_quadratic_lower`, `polynomial_rank_one_budget`. |
| C | Thirteen affine products suffice for both maps. Independently, the 31 polar matrices all have rank ten. The counts of sorted systematic row tails at depths zero through five are 1, 64, 1,400, 10,920, 21,840 and 0. | `python3 -B research/mul5/verify_field32_code.py`, about 0.7 seconds. All 1,024 inputs and every systematic extension are checked. |

The runner compares the complete axiom output, including the declarations in the dependency, with [the manifest](axioms.txt). Lean is fixed to compiler commit `470d5ce1400764999581fd26d5d72b00d990b0f4`. Standard axioms in use are `propext`, `Classical.choice` and `Quot.sound`. No exhaustion of unrestricted 11- or 12-gate circuits is asserted.
