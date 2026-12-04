# Which forbidden permutations admit efficient weighted counting?

For a rational matrix, sum the products selected by permutations avoiding a fixed pattern. The unsigned sum and the signed sum have the same seven tractable patterns. For two distinct forbidden patterns of length four, the classification has 173 tractable pairs and 103 hard pairs. The hard instances use binary matrices with at most two entries equal to one in each row and column.

The counting-hardness statement composes the drawing-to-matrix reduction with [planar visibility representations](https://doi.org/10.1007/BF02187705) and [planar vertex-cover counting](https://core.ac.uk/download/pdf/82063901.pdf#page=9). Complementing a vertex cover gives an independent set.

The single-pattern question is a case of Curticapean’s Problem 7, Question 1 in the [Dresden booklet](https://tmuetze.de/papers/booklet24.pdf#page=10). Counting occurrences in a text permutation has different inputs.

For the weighted grammar check, [sources.tsv](checks/sources.tsv) identifies the PermPAL specification or local TileScope construction behind each table. See [PermPAL](https://permpal.com/). The formal reduction from a bar-visibility drawing is in [ClassesFinal42](lean/ClassesFinal42.lean). The pair reduction is in [PairsReduction43](lean/PairsReduction43.lean).

## Mathematical notes

- [Prescribed chains and parity counting](chain.md)
- [Evaluation algorithms for two forbidden patterns](evaluation.md)
- [Cycles and projections in monotone grids](grids.md)
- [What happens if a determinant excludes one permutation pattern?](introduction.md)
- [Two forbidden patterns of length four](pairs.md)
- [Poset structure and the cost of counting](posets.md)
- [Classification for a single forbidden pattern](single.md)
- [Bounded incidence treewidth and evaluation tables](treewidth.md)

## Verification

Run these commands from this directory. The two Lean scripts use the repository root’s Lean 4.19 toolchain and Mathlib dependencies. Run lake exe cache get at the root first.

```sh
python3 checks/count_pairs.py
python3 checks/boards42.py
python3 checks/weighted.py
./lean/verify-classes42.sh
./lean/verify-pairs43.sh
```
