# How many determinants can replace a permanent?

For affine determinantal representations over the integers modulo four, the size is at least (N²−N+2)/2 for N≥2. The equality required here is a formal polynomial identity. For a different model, a family of exceptional row pairs separates evaluations by Pfaffians from sums of determinants with fixed entry masks.

The coefficient ring, allowed matrix entries and quantification over masks differ between these bounds. The manuscripts specify each model.

The size bound is [modFour_quadratic](../proofs/Core/DCHessianLower.lean). In size four the certified interval used here is 11 through 15.

## Mathematical notes

- [Expanding by signs and bad cycles](cycle-layers.md)
- [Determinantal representations modulo four](mod-four.md)
- [Weights with exceptional pairs of rows](pfaffians.md)

- [The number of entrywise masks modulo four](mask-counts.md)

## Verification

Run these commands from this directory. Install python-flint in the active Python environment first.

```sh
python3 checks/separation_check.py
```
