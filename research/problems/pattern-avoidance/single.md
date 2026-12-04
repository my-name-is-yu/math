# Classification for a Single Forbidden Pattern

## Final Theorem

The namespace is `PermanentMod.Cycle42`. The following declaration appears in ClassesFinal42.lean.

```lean
theorem hard_reduction {k : ℕ} (τ : Perm (Fin k)) (hk : 3 ≤ k) (he : ¬ easy τ)
    {X : Type*} [LinearOrder X] {v e : ℕ} (d : Drawing X v e) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      n ≤ (2*k+1)*budget v e + k + 2 ∧ SparseBinary A ∧
      perAvoid (Avoid τ) A = (d.count : ℤ) ∧ detAvoid (Avoid τ) A = (d.count : ℤ)
```

A `Drawing` consists of horizontal bars ordered by height and vertical edges that meet the two bars at their endpoints without being blocked by any intervening bar. Isolated vertices, vertices of degree 1, and edges with the same horizontal coordinate are allowed. The quantity `d.count` counts subsets of vertices that contain no pair of endpoints of the same edge. The predicate `SparseBinary` requires every entry to be 0 or 1 and every row and column to have at most two nonzero entries. The budget is `budget v e = 4*(v*(8*M+7)+8*M+4)+4`, where `M=(2*v+e)*(e+1)`.

The following declarations in ClassesLocal42.lean verify only that the two predicates as defined partition the nonempty forbidden patterns, including a finite check for lengths 1 and 2. The complexity-theoretic content lies in `hard_reduction` above. The algorithms for the easy cases rely on separate results. Words in Lean use zero-based indexing.

```lean
def easyWords : List (List ℕ) := [[0],[0,1],[1,0],[0,2,1],[1,0,2],[1,2,0],[2,0,1]]
def easy {k} (τ : Perm (Fin k)) := Cert.word τ ∈ easyWords
def hard {k} (τ : Perm (Fin k)) := 3 ≤ k ∧ Cert.word τ ∉ easyWords

theorem dichotomy {k : ℕ} (τ : Perm (Fin k)) (hk : 0<k) :
    (easy τ ∨ hard τ) ∧ ¬(easy τ ∧ hard τ)
```

## Why Local Checks Suffice for Arbitrary Graphs

1. Use an odd-length cyclic permutation for each vertex. The perfect matchings on the board's support are in bijection with the assignments of a binary choice to each vertex, and all terms have the same sign. After undoing the symmetry applied to the word, use two mandatory points to make the common sign positive.
2. The two rank tables used to check each edge each specify the ranks of 12 movable terminals and 3 mandatory terminals. If both endpoints are selected, the sequence of points specified by the certificate can be read off from the 12 candidate points in three consecutive cells. This sequence realizes the forbidden word in the chosen orientation.
3. When the selected vertices form an independent set, row order agrees with column order within each cell, and inversions can occur only between adjacent cells. Any occurrence of 321 would have three distinct cell indices, with every pair differing by at most 1. This is impossible. The certificate also checks that the forbidden word in the chosen orientation contains 321. Since this argument applies to the entire board, there is no need to enumerate avoidance conditions in proportion to the board's length. Proof for valid selections, occurrences upon violation, and their connection to the board construction

The general conjecture that “every occurrence lies within a bounded number of consecutive cells” requires connectedness. If the inversion graph is connected, an occurrence of length $k$ lies within at most $k$ consecutive cells (`local_span`). The two inversions of 2143 can lie in two cells arbitrarily far apart (`split_span`). Indeed, an occurrence of 2143 in $21\oplus\mathrm{id}_m\oplus21$ must use the inversions at both ends. For disconnected words, the board proof above uses only the one-way implication that a violation produces a specific local occurrence.

```lean
theorem local_span {k : ℕ} (τ : Perm (Fin k)) (con : Connected τ) (c : Fin k → ℕ)
    (near : ∀ i j, i<j → τ j<τ i → c i ≤ c j+1 ∧ c j ≤ c i+1)
    (a b : Fin k) : c b < c a+k

theorem split_span (D : ℕ) :
    ∃ (τ : Perm (Fin 4)) (c : Fin 4 → ℕ), Cert.word τ = [1,0,3,2] ∧
      (∀ i j, i<j → τ j<τ i → c i=c j) ∧ c 0+D<c 3
```

For example, 241635 itself contains no 321. Reflecting its values gives 536142, which has values 5, 3, and 1 at positions 1, 2, and 4. The occurrence witness in this orientation is `[9,3,10,6,4,7]` in zero-based candidate indices. The rank tables for both axes and the witness can be reproduced with `templates42.certificate((1,3,0,5,2,4))`.

## Word Coverage and Board Cross-Checks

| Length | Words remaining from the previous cycle | All words checked in this cycle whose increasing and decreasing subsequences have length at most 3 | Unprocessed | Words for which boards were constructed |
|---:|---:|---:|---:|---:|
| 6 | 14 | 306 | 0 | 14 |
| 7 | 290 | 882 | 0 | 5 |
| 8 | 1,074 | 1,764 | 0 | 5 |
| 9 | 1,368 | 1,764 | 0 | 5 |
| Total | 2,746 | 4,716 | 0 | 29 |

For each of the 644 symmetry classes, the checks cover both rank tables, the positions of the occurrence upon violation, and the positions of the 321 occurrence. For each word, the checks also verify exact agreement with the result of applying the symmetry. The coverage argument starts with all 120 permutations of length 5. The largest letter is inserted at each position, and any branch in which a monotone subsequence of length 4 appears is pruned. Lean proves that such a subsequence persists in every descendant and that every word that belongs on the list appears in the insertion tree. Combining `Library.cover` with `Book.interval` makes the proof independent of the completeness of the external generator's enumeration. Existing theorems were reused for lengths 10 and above, lengths 3–5, and cases with longer monotone subsequences. Definitions of the certificates and insertion tree, and the proof of universal coverage

| Verification level | Scope verified in this cycle |
|---|---|
| Lean, using only standard axioms | The reduction for every visibility representation and every word in scope, the explicit bound on the board order, the bound on the support, both counting identities over the integers, universal coverage by the finite certificates, the exclusive case split with the seven easy words, the span bound for connected occurrences, and the counterexample for 2143 |
| Script cross-checks | For each of the 29 words, three graph types were tested in this order, a path on four vertices, a triangle, and one edge plus an isolated vertex. The new construction yielded 87 boards and 928 permutations on their supports. The independent-set counts were 8, 4, and 6, respectively. The board orders were 654, 533, and 161, respectively. Both counts agreed on all 87 boards, with 0 discrepancies. |
| Prose only and links to external results | The step of obtaining a visibility representation from a general planar graph, the complexity of the source problem, and the construction time in a model of computation. The integer identities above require none of these as assumptions. The running times of the existing algorithms for the easy cases also fall outside the scope of this cycle's formalization. |
