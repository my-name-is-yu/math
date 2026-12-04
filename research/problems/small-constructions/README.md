# Finite counterexamples and restricted counting models

On the Paley graph of order 13, optimal colorings can be tested against every nonzero cyclic shift and every relabeling of the colors. Other notes give bounds for moment decompositions, an Euler partition counterexample, and explicit arithmetic constructions for fixed clique sizes.

The Paley graph and its [chromatic number](https://cs.indstate.edu/ge/Paley/chromatic.html) are classical. For rational edge weights, the five-partite clique sum takes N^(3.873657+o(1)) arithmetic operations assuming ω=2. An earlier [preprint, §6](https://arxiv.org/abs/2611.09764) describes the subquartic five-vertex idea.

## Mathematical notes

- [Cyclic shift defects on the Paley graph of order 13](coloring.md)
- [Recovering binary coordinates from constraint tables](coordinates.md)
- [Cross-blocks in three-dimensional matching](cross-blocks.md)
- [Computing sums of cubes from cut ranks](cut-rank.md)
- [The layer with two even cycles](cyclic-layers.md)
- [Euler partitions and a multigraph counterexample](euler.md)
- [Weighted clique sums in five-partite graphs](five-clique.md)
- [Star weight changes preserve the undirected Hamiltonian cycle sum](local-complement.md)
- [Exact counts of moment nodes](moments.md)
- [Mixing roots while preserving the Hamiltonian coefficient](necklace.md)
- [Sums of powers of quadratic forms](quadric-powers.md)
- [Recovering a grid from triangle adjacency](sheet.md)
- [The lattice of terminal signatures](signatures.md)
- [A lower bound on the spread of candidate families](spread.md)
- [Reducing the branching in swap constructions](swaps.md)

- [Edge colorings with prescribed boundary data](boundary-colors.md)

## Verification

Run these commands from this directory.

```sh
python3 checks/k1r15_shift_probe.py --audit
python3 checks/explore14-residual.py
```
