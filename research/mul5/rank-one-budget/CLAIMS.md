# Claims and verification

L is a proof checked by the pinned Lean kernel. C is a finite certificate replayed by a checker. Run `./research/mul5/rank-one-budget/verify.sh`. Lean is fixed to compiler commit `470d5ce1400764999581fd26d5d72b00d990b0f4`. The complete proof, circuit model and certificate are included.

| Level | Claim | Verification |
| --- | --- | --- |
| L | For a physical history of nonzero high rank one, one flat circuit with length at most k+b−2 contains **all** its quadratic readouts. If b≤2 the transfer preserves the budget. | `EightInputLifts.RankOneBudget.low_birth_bound`, `transfer_of_two_low_births`. The existential gate witnesses in `History.step` must be available from the actual earlier wires. |
| L | The same conclusions hold with the number of nonquadratic output gates in place of b. | `high_count_bound`, `two_high_gates_transfer` in the same namespace. |
| L | A corrected quadratic product involving the high class as an operand costs at most one additional flat gate. A repeat high output produced from two quadratic operands costs at most two. | `step_budget` in the same namespace. All Boolean cases and both support bounds are kernel-checked. |
| L | On any Boolean cube a quadratic function of relative weight at most (1−2⁻ˢ)/2 admits at most s affine products. Weight strictly below 3/8 needs at most one. | `EightInputLifts.WeightBudget.remove_pair`, `flat_of_weight`, `one_of_strict_three_eighths`. |
| C | The published six-AND five-output example has b=3, high rank one, unrestricted optimum six and all-quadratic optimum seven. Thus equality occurs in the first case allowing a one-gate gap. | `python3 -B check_counts.py` computes all operand degrees on 64 inputs in two ways (about 0.5 s). `python3 -B transfer-gap/verify.py` checks both circuits and all 1,024 closed-space obstructions. |

All eight new Lean declarations print exactly `[propext, Classical.choice, Quot.sound]`. Four declarations in the imported flattening library also print their complete axiom lists. A clean build of the three modules took 3.5 seconds in the development environment. The complete ordered output, including full theorem names, is checked by the runner. [Axiom manifest](axioms.txt)

The general proof depends only on the bundled semantic circuit library and Lean's standard library. The finite sharpness example separately uses the enclosed tables and closed-space checker. The lower bound for the same witness is also available as a Lean theorem in the integration branch. [Circuit-model statement](https://github.com/my-name-is-yu/math/blob/21ba223/research/mul5/GapCircuitExact.lean)
