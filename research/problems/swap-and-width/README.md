# What do rank and width constraints cost in an exact decomposition?

The swap-operator estimates use the sum of the geometric means of two matrix ranks. Related results give lower bounds on the number of bits needed for direct local recovery on an expander. Each bound uses the decomposition or recovery model specified in its note.

The one-product residual-rank bound has a [public proof by Obuchi](https://github.com/ObuchiYuki/small-open-problems/tree/6b4bda82301ed4b7d49e04ef6e53547355bdc242/problems/swap-minus-low-schmidt-rank).

For the finite threshold through q=41 and product bounds see [the formalization](lean/Phi.lean). Its own lakefile pins Mathlib.

## Mathematical notes

- [有理交換分解の費用](rational-swap.md)
- [展開グラフでのヒント長](recovery.md)
- [再配線の補正ラベルと固定切断](rewiring.md)
- [固定切断と幅の下界](tradeoff.md)

## Verification

Run these commands from this directory.

```sh
cd lean
lake build
lake env lean Audit.lean
lake env lean PowerAudit.lean
```
