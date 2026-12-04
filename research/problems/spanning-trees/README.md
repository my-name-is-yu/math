# Can a spanning tree have exactly the prescribed leaves?

For a prescribed set of leaves, the one-sided randomized algorithm takes O*(((3+√17)/4)ⁿ) time. Related constructions handle prescribed child counts, two simultaneous tree constraints and the total weight of trees with an even number of leaves modulo powers of two.

An arbitrary leaf-set predicate was already supported by [Casel et al.](https://hpi.de/friedrich/docs/publications/2020/DAM_b.pdf).

## Mathematical notes

- [偶数枚の葉をもつ木の重み和](even-leaves.md)
- [葉集合の一致と二択の共通木](proof.md)

## Verification

Run these commands from this directory.

```sh
python3 checks/a14_leaf.py
```
