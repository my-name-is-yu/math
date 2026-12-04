# Where are the tractable points for inversion and cycle weights?

For fixed algebraic parameters q and α, weight a permutation by q raised to its inversion number and α raised to its number of cycles. On nonnegative integer matrices, exact evaluation is polynomial on the axes and at (−1,1) and (1,−1). Elsewhere it is #P-hard under polynomial-time Turing reductions. Bounded support degree changes the answer for the q-line.

The reductions use existing hardness results, including the fermionant. Compare [Hung and Kuo](https://arxiv.org/abs/2302.08083) for q-permanents.

Formal statements include the [fourth-root reduction](../proofs/Core/QLineIOracle.lean) and [Gauss-sum evaluator](../proofs/Core/QLineGaussElimination.lean).

## Mathematical notes

- [Eliminating the cycle weight](cycle-weight.md)
- [First derivatives with respect to the weights](derivative.md)
- [Reductions for inversion weights](q-line.md)
