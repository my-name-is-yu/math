# What do rank and width constraints cost in an exact decomposition?

The swap-operator estimates use the sum of the geometric means of two matrix ranks. Related results give lower bounds on the number of bits needed for direct local recovery on an expander. Each bound uses the decomposition or recovery model specified in its note.

The one-product residual-rank bound has a [public proof by Obuchi](https://github.com/ObuchiYuki/small-open-problems/tree/6b4bda82301ed4b7d49e04ef6e53547355bdc242/problems/swap-minus-low-schmidt-rank).

For the finite threshold through q=41 and product bounds see [the formalization](lean/Phi.lean). Its own lakefile pins Mathlib.

## Mathematical notes

- [The cost of rational swap decompositions](rational-swap.md)
- [Hint length for recovery on expanded graphs](recovery.md)
- [Correction labels and fixed cuts under rewiring](rewiring.md)
- [Lower bounds for fixed cuts and width](tradeoff.md)

## Verification

Run these commands from this directory.

```sh
cd lean
lake build
lake env lean Audit.lean
lake env lean PowerAudit.lean
```
