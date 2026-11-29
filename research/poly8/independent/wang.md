# Independent reconstruction of the six-term restriction table

Run from `research/poly8` with Python 3.10 or later. The output file has one line per dual subspace, with two decimal integers: the membership bitmask (including bit zero) and the proved rank bound on its annihilator.

```sh
python3 -B independent/wang.py --output /tmp/wang-six.tsv
```

The implementation was written from the mathematical argument in [RANK.md](../RANK.md). Its only data input is the list of constraint generators and proposed lower bounds in [Wang's pinned table](../proofs/wang/cert_full_q02_n06.pb.txt). It ignores the proof tags, upper bounds and compressed search trees. Each output row therefore has a new derivation even if a saved proof tree is damaged or missing.

**Reconstruction.** Start with the zero dual subspace and repeatedly adjoin every distinct coset to each space in a level. By extending a basis one vector at a time this generates all subspaces. Over coefficient polynomials the two substitutions are reversal (homogenized at degree five) and translation by one. The checker verifies their involutions and their product identities at all 4,096 input pairs, with reversal at degree ten on the output. It also verifies input exchange. The two induced dual permutations generate a six-element group. Expanding each representative by the whole group gives disjoint orbits whose union equals the independently generated set of subspaces.

For a candidate rank bound `L` on the input domain annihilated by `E`, first take the dimension of the span of every product of an input in the domain with a right monomial. Each summand contributes at most one output vector. If this dimension is too small to certify `L`, test budget `L−1` on first forms alone. The effective nonzero forms are the nonzero cosets modulo `E`. For every strict superspace `F` of `E`, at most `L−1−bound(F)` occurrences can belong to `F/E`: restricting the input further to the annihilator of `F` kills every such occurrence once, even when several occurrences use the same form. A shorter decomposition can be padded to the budget using arbitrary nonzero first forms with zero outputs.

The point inequalities give an upper multiplicity for each coset. Create that many slots, enumerate subsets of the required size, and delete future slots of an inequality only after its capacity has been reached. Omitting duplicate subsets from the search is unnecessary. Negative capacity rejects a budget immediately. Proofs proceed from larger dual spaces to smaller ones, so every bound used in a restriction was established earlier. As a positive control the search permits six slots for multiplication on a one-dimensional left input, where seven would be a false lower bound.

**Result.** All 547 orbit claims were certified: 121 by the output dimension, 426 from the restricted budgets. This search visited 1,257 recursive nodes. The numbers of actual spaces by dual dimension 0 through 6 were 1, 63, 651, 1,395, 651, 63, 1. The unrestricted bound is 16. At the three evaluation forms the single-constraint bound is 14 and at every other form it is 15. The audit took 3.45 seconds wall time with Python 3.12.8 on arm64 macOS. These figures certify the capacity table used by the subsequent rank-16 exclusion.
