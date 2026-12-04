# Can a spanning tree have exactly the prescribed leaves?

For a prescribed set of leaves, the one-sided randomized algorithm takes O*(((3+√17)/4)ⁿ) time. Related constructions handle prescribed child counts, two simultaneous tree constraints and the total weight of trees with an even number of leaves modulo powers of two.

An arbitrary leaf-set predicate was already supported by [Casel et al.](https://hpi.de/friedrich/docs/publications/2020/DAM_b.pdf).

## Mathematical notes

- [Weighted sums of spanning trees with an even number of leaves](even-leaves.md)
- [Exact leaf sets and common trees with binary choices](proof.md)

## Verification

Run these commands from this directory.

```sh
python3 checks/a14_leaf.py
```
