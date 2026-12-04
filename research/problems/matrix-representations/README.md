# How many determinants can replace a permanent?

For affine determinantal representations over the integers modulo four, the size is at least (N²−N+2)/2 for N≥2. The equality required here is a formal polynomial identity. For a different model, a family of exceptional row pairs separates evaluations by Pfaffians from sums of determinants with fixed entry masks.

The coefficient ring, allowed matrix entries and quantification over masks differ between these bounds. The manuscripts specify each model.

At `n = 4` the general bound gives `m ≥ 7`. The [mathematical note](mod-four.md) reports the sharper interval 11 through 15. The declarations it cites for those two bounds, `DCLadder.four_unconditional` and `GrenetFour.fifteen_witness`, are absent from this checkout.

## Mathematical notes

- [Expanding by signs and bad cycles](cycle-layers.md)
- [Determinantal representations modulo four](mod-four.md)
- [Weights with exceptional pairs of rows](pfaffians.md)

- [The number of entrywise masks modulo four](mask-counts.md)

## Verification

**Quadratic lower bound (Lean).** [`DCHessian.modFour_quadratic`](../proofs/Core/DCHessianLower.lean) applies to any affine matrix of size `m` whose determinant equals the formal permanent modulo four. For `n ≥ 2`, it proves `n + (n−1).choose 2 ≤ m`, the bound in the opening paragraph. From this directory, use the pinned Lean 4.33.1 project to build the theorem and display its axiom dependencies.

```sh
cd ../proofs
lake exe cache get
lake build Core.DCHessianLower
```

The local build of commit `115297e0` exited with code 0 and reported

```text
'DCHessian.modFour_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Finite separation checks (Python).** From the directory containing this README, with `python-flint` installed, run the checker below.

```sh
python3 checks/separation_check.py
```
