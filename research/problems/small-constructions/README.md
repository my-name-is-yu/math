# Finite counterexamples and restricted counting models

On the Paley graph of order 13, optimal colorings can be tested against every nonzero cyclic shift and every relabeling of the colors. Other notes give bounds for moment decompositions, an Euler partition counterexample, and explicit arithmetic constructions for fixed clique sizes.

The Paley graph and its [chromatic number](https://cs.indstate.edu/ge/Paley/chromatic.html) are classical. For rational edge weights, the five-partite clique sum takes N^(3.873657+o(1)) arithmetic operations assuming ω=2. An earlier [preprint, §6](https://arxiv.org/abs/2611.09764) describes the subquartic five-vertex idea.

## Mathematical notes

- [Cyclic shift defects on the Paley graph of order 13](coloring.md)
- [制約表から二進座標を復元する](coordinates.md)
- [三次元マッチングの交差ブロック](cross-blocks.md)
- [切断の階数から、立方体の和を一括計算する](cut-rank.md)
- [偶数長の巡回を二つ選ぶ層](cyclic-layers.md)
- [Euler 分割と多重グラフの反例](euler.md)
- [5部グラフでのクリーク和](five-clique.md)
- [星に沿った重み変更で、無向 Hamilton 巡回の重み和は保存される](local-complement.md)
- [厳密なモーメント節点数](moments.md)
- [同じハミルトン係数を保つ根の混合と h](necklace.md)
- [二次形式の冪の和](quadric-powers.md)
- [三角形の隣接関係から格子を復元する](sheet.md)
- [端子署名の格子](signatures.md)
- [候補族の散らばり下界](spread.md)
- [交換の分枝削減](swaps.md)

- [境界指定を持つ辺彩色](boundary-colors.md)

## Verification

Run these commands from this directory.

```sh
python3 checks/k1r15_shift_probe.py --audit
python3 checks/explore14-residual.py
```
