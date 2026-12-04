# Which forbidden permutations admit efficient weighted counting?

For a rational matrix, sum the products selected by permutations avoiding a fixed pattern. The unsigned sum and the signed sum have the same seven tractable patterns. For two distinct forbidden patterns of length four, the classification has 173 tractable pairs and 103 hard pairs. The hard instances use binary matrices with at most two entries equal to one in each row and column.

The single-pattern question is a case of Curticapean’s Problem 7, Question 1 in the [Dresden booklet](https://tmuetze.de/papers/booklet24.pdf#page=10). Counting occurrences in a text permutation has different inputs.

For the weighted grammar check, [sources.tsv](checks/sources.tsv) identifies the PermPAL specification or local TileScope construction behind each table. See [PermPAL](https://permpal.com/). The formal reduction from a bar-visibility drawing is in [ClassesFinal42](lean/ClassesFinal42.lean). The pair reduction is in [PairsReduction43](lean/PairsReduction43.lean).

## Mathematical notes

- [指定鎖と偶奇計数](chain.md)
- [二重禁止の評価アルゴリズム](evaluation.md)
- [単調格子の閉路と射影](grids.md)
- [行列式で、ある並び方だけを禁じたら？](introduction.md)
- [長さ4の二重禁止](pairs.md)
- [半順序の形と計数の費用](posets.md)
- [単独禁止の分類](single.md)
- [有界な入射木幅と評価表](treewidth.md)

## Verification

Run these commands from this directory. The two Lean scripts use the repository root’s Lean 4.19 toolchain and Mathlib dependencies. Run lake exe cache get at the root first.

```sh
python3 checks/count_pairs.py
python3 checks/boards42.py
python3 checks/weighted.py
./lean/verify-classes42.sh
./lean/verify-pairs43.sh
```
