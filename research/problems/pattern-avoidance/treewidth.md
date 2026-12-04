# Bounded Incidence Treewidth and the Evaluation Table

The following declaration is in `GeneralWidth.Chart`. The finite basis is a family indexed by `Fin b`. The empty basis, the empty permutation, and forbidden words of length zero are allowed. The evaluation is signed when `s = true`. Each entry of the input matrix may have its own weight.

```lean
theorem treewidth_evaluation {R : Type*} [CommRing R] {k : Fin b → ℕ}
    (B : ∀ j,PermN (k j)) (w : ℕ) (s : Bool) (A : Matrix (Fin n) (Fin n) R)
    (width : ∀ σ∈basisClass B n,treewidthLE w σ) :
    table B (6*(w+2)) s A = (if s then detC (basisClass B n) A else perC (basisClass B n) A) ∧
    (names n (6*(w+2)) (depth (6*(w+2)) k)).card ≤
      (n+1)^(24*(w+2))*controls (6*(w+2)) (depth (6*(w+2)) k)
```

The incidence graph joins points in consecutive positions and points with consecutive values. The predicate `treewidthLE w σ` asserts that there is a finite rooted tree of bags with arbitrary branching, each containing at most $w+1$ points, such that the bags cover every vertex, some bag contains both endpoints of each edge, and the bags containing any given vertex form a connected subtree. Adjacent bags may differ arbitrarily. Arbitrary branching is represented by attaching child trees one at a time to the root of the parent tree. The connectivity condition requires that any vertex appearing on both sides of a tree edge belong to the bags at both endpoints of that edge. Lean’s `binarize` shows that duplicating the parent bag at a branch preserves the maximum bag size, the vertex set, and edge coverage. An unrooted tree can be rooted at any bag. Lean also contains the proof that an ordinary binary tree decomposition can be converted into a nice tree decomposition with empty leaves, single-point introduce and forget nodes, and join nodes whose bags agree with those of both children. The original edge coverage condition implies that all neighbors of a point being forgotten are among the current or previously encountered vertices. Arbitrary branching and binarization, conversion from a binary tree decomposition, and the connection from nice decompositions to the table

| Width assumption | Evaluation target | Boundary bound $h$ passed to the table | Status |
|---|---|---:|---|
| No width assumption, empty basis | Permutations whose canonical tree has width at most $h$ | $h$ | Lean `empty_evaluation` |
| No width assumption, arbitrary finite basis | Permutations that avoid the basis and whose canonical tree has width at most $h$ | $h$ | Lean `general_evaluation` |
| Every avoiding permutation admits a tree in which the sum of the interval counts on the two axes is at most $d$ at each node | The entire class | $3d$ | Lean `bounded_class_evaluation` |
| Every avoiding permutation has incidence treewidth at most $w$ | The entire class | $6(w+2)$ | Lean `treewidth_evaluation` |
| The number of intervals of unused columns is at most $v$ at every row | The permutation passes the cutoff | $3(v+1)$ | Lean `slot_tree`, `cutoff_of_slots` |

Every permutation has a witness with all its points in a single bag. Thus, for the empty basis, taking, for example, $h=6(\max(0,n-1)+2)$ recovers the ordinary permanent and determinant for every input (Lean `single_bag`, `exhaustion`).

The canonical tree, an optimal two-axis tree, and the minimum treewidth of the incidence graph are distinct. **For a class without a width guarantee, a theorem extracting exactly the terms whose minimum incidence treewidth is at most a specified value remains to be established**. The permutation 2641735 already illustrates the distinction at the canonical-width cutoff. The sum of the interval counts on the two axes, minimized over all partitions, is 3, while the canonical tree gives 4. When every permutation in the class satisfies a width bound, enlarging the budget as prescribed by the theorem recovers all weights exactly. Reproducing the example

## The Canonical Tree and Finite Control

The cost $c(U)$ of a partial permutation $U$ is the sum of the numbers of maximal intervals in its row and column projections. The empty set has cost 0, and a singleton has cost 2. To split a node into two parts, choose a nonempty proper subset $W$ by minimizing first $\max(c(W),c(U\setminus W))$ and then the bit vector of $W$ in increasing row order. In a partial permutation, the row set alone determines $W$. The minimizer is therefore unique, so there is no multiple counting in any ring characteristic.

Add an outward edge at each end of each of the two paths, one in position order and one in value order. The number of edges crossing the boundary of $U$ is then $2c(U)$. Charge one unit for each crossing edge to its endpoint in $U$ and split this weight using the original tree of width $d$. When the total weight is large, a suitable subtree contains between one third and two thirds of it. Even after adding the edges of the original tree cut to one side, the bound increases by at most a factor of 3. When the total weight is small, a single point can be split off. Such a partition also exists when $U$ does not coincide with a node of an optimal tree, so choosing a split greedily at each step does not compound the factor of 3. In an incidence tree decomposition, the first coordinate of each interval of the forgotten region on either axis is either 0 or immediately after a point of the current bag on that axis. If the bag has size $w+1$, the total number of intervals on the two axes is at most $2(w+2)$. The splitting lemma, the connection to the two-axis formulation, and the construction of a tree from bags

The table is indexed by the row set, the column set, and the following finite control information. Let $m=\max(2h+1,\max_j |B_j|)$. For each two-coloring of the points, form the set of all observations on at most $m$ named points. Each observation records each point’s interval name on both axes, its color, and the two orders. The control stores the collection of all such sets realizable by a coloring. To certify that a competing split creates $k+1$ intervals of one color, it suffices to exhibit $k+1$ points of that color and at most $k$ intervening separators. If a coordinate missing from the parent itself serves as a separator, the differing interval names provide the witness. The children’s controls allow one to transfer both the existence of a competing split of lower cost and, in a tie, the fact that the competing split has the earlier color at the first row where the two differ. To detect a forbidden word, take its points as the named points. The sign is the product of the signs determined by the inversion parities of the reorderings on the row and column sets. Interval witnesses, transfer of competing splits, and signs

Lean gives the following bound on the number of indices in one layer.

$$
 S\le (n+1)^{4h}\,2^{2^{(1+2h^2)^m(2^{m^2})^2}} .
$$

There are at most $S^2$ pairs of children per index and $n+1$ layers. With a shared table, evaluation takes $O((n+1)S^3)$ ring operations. This bound is polynomial in $n$ only when the lengths of the finite basis elements and the width are fixed.

**Generating transitions.** The Lean equality uses `Classical.choose` to select representatives of realized controls. If preprocessing had to examine every partial permutation or every two-coloring, the state count alone would not establish a uniform algorithm. To generate transitions uniformly, process only the indices reachable from the empty partial permutation and singletons. Store one partial permutation per index and one representative coloring for each distinct observation set. Combining the children’s representative colorings independently yields all observation sets of the parent. The observations for a fixed coloring can be computed from at most $(n+1)^m$ samples. Any better split has cost at most $h$, so it suffices to enumerate candidate endpoints of row and column intervals. Store reachability separately from the ring value. A state whose value cancels to zero can still contribute to the control of a later state. With this method, transition generation takes $f(h,B)(n+1)^{O(h+m+1)}$ time for finite-set and coordinate operations, with ring operations counted separately. The combination of representative colorings, the sample bound, and the completeness of the interval candidates are formalized in Lean. The correspondence between the time analysis above and the implementation is described in prose. A clocked theorem for a sequential machine remains to be established. Lemmas used for transition generation
