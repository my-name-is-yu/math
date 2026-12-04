# A Sieve for Undirected Hamiltonian Cycles Using a Given Independent Set

The input consists of a finite simple undirected graph G on n vertices, an explicitly given independent set I (i=|I|, a=i/n), and an error bound 0<δ≤1/2. The output is a bit indicating whether G has a Hamiltonian cycle. The algorithm always returns NO on NO instances, and its false-negative probability on YES instances is at most δ. In a bit computation model with independent fair bits, the running time is poly(n,log(1/δ))·2^{nE(a)+o(n)}, and the workspace is poly(n,log(1/δ)) bits. The independence of I can be checked. The theorem assumes that I is supplied as input. If a separate procedure is used to find I, its time and space costs must be added.

Let D(q)=1+2q−q² and L(q)=(1+√(1+4q(1−q)))/2. Then

$$
E(a)=\begin{cases}
1-\max_{0\le q\le1}\{a\log_2 D(q)+(1-3a)\log_2 L(q)\}, &0\le a\le1/3,\\
1-a, &1/3\le a\le1/2 .
\end{cases}
$$

For n<3, the answer is NO under the simple-cycle convention. Mathlib's convention for a single vertex differs, with no effect on the theorem here for n≥3. If i>n/2, the answer is NO because the vertices of I cannot all have distinct successors in V∖I. At i=0, the base is 4/(1+√2), and at i=n/3, the exponent is 2/3. The independent set need not be maximum. To attain the stated bound, we run the algorithm across a polynomial number of candidate pairs (partition size, exact layer). The analysis allows the favorable pair to depend on the cycle.

## 1. The Exact Layer for an Arbitrary Partition

Let G be a simple undirected graph with n≥3, let V=X⊔Y, and let x=|X|≥2. Fix one root in X. We test for a Hamiltonian cycle containing exactly m edges with both endpoints in X. The label set is the disjoint union of Y and m distinct dummy labels, with d=|Y|+m. Assign a commuting variable z_j to every label. Give each real edge an independent weight variable. Distinguish edges entering the root from edges leaving it, and treat all other edges as undirected. For direct edges within X, use separate edge weights for each dummy label. The variables are indexed by edge, dummy label, and direction where applicable. Give absent edges weight 0.

Construct a matrix A on X with zero diagonal. For u≠v, sum the following terms.

1. For each dummy label j, the weight of the direct edge uv multiplied by z_j.
2. For every walk from u to v that visits exactly l internal vertices in Y (1≤l≤|Y|), the product of its edge weights. Multiply by the corresponding z_j at each visit. Repeated visits to internal vertices are allowed.

The test polynomial is the coefficient of the product of all label variables in det A. In characteristic 2, the permutation signs disappear. Each term contributing to this coefficient uses every label exactly once. Thus the walks are simple and have pairwise disjoint sets of internal vertices, and the dummy labels assigned to direct edges are distinct. If a permutation has multiple cycles, choose the first cycle avoiding the root in the order of minimum vertex, then reverse the cycle along with every path it traverses. Even for a compressed cycle of length 2, the swap has no fixed point because the label sets of the two arcs are nonempty and disjoint. The weights are equal, so the two terms cancel.

Each remaining term expands a single cycle on X into an oriented Hamiltonian cycle of G. For each cycle with the specified m, one can choose an orientation and a bijective assignment of the dummy labels. The monomial determines the original edge set, the direction of entry into the root, and the dummy-label assignment, so each such term survives with coefficient 1. Thus the polynomial is nonzero if and only if the specified layer is a YES instance. This equivalence relies on distinguishing directions at the root and distinguishing dummy labels on direct edges.

**Evaluation.** Set the z_j to the indicators of each subset, extract the component of total degree d, and sum the 2^d results. If a term omits any label, the two choices for including that label in a subset cancel. A term of degree d that uses all d labels has every exponent equal to 1. Multiply the indicators by a scalar t and extract [t^d] by interpolation. For each subset and each t, compute every matrix entry by walk dynamic programming that tracks only the last internal vertex and the number of steps, then compute the determinant by elimination. The degree is at most x·max(1,|Y|). Choose a binary extension field with more elements than this degree and at least 2n elements. An irreducible polynomial of degree O(log n) can be found in poly(n) time even by exhaustively enumerating monic candidates and testing all monic factors of degree at most half the candidate degree. Choose the input edge weights independently and uniformly from the field. Every surviving monomial is a product of n edge weights, so the probability of a zero evaluation in a nonzero layer is at most n/|field|≤1/2. The multivariate root bound follows by induction on the number of variables, accounting for the vanishing of the leading coefficient and counting roots in the last variable. Sequential interpolation, the subset counter, the walk vectors, and the elimination matrix require polynomial space. Each layer takes O*(2^d) bit time. Use the same edge weights in all terms of a trial. This corresponds to Lemmas 4, 6, and 9 and the polynomial-space evaluation in §4 of Björklund's paper. [Björklund's paper](https://arxiv.org/pdf/1008.0541)

To include x≤1, switch to an O*(2^n) test on the original graph. In this case, a simple cycle has m=0. Count closed walks of length n from the root, summing over all subsets of the nonroot vertices as the vertices allowed to be visited. Only closed walks that use every vertex survive, with the same weight and root-direction conventions as above. The cost is 2^{n−x+O(1)}, so the same budget applies. The loopless compression can be omitted for X of size 0 or 1.

## 2. Success Probability and Budget for Uniform Sampling Within a Layer

Fix a witness H for a YES instance. Let U=V∖I and N=n−i. If i>0, then H−I consists of i nonempty paths on a total of N vertices. If i=0, keep the single cycle. Choose a uniformly random x-element subset X of U and let Y=V∖X. Let m(X) be the total number of edges in the remaining paths whose endpoints both lie in X. Let c(x,m) count the choices satisfying |X|=x and m(X)=m. Then the probability of matching the layer is exactly c(x,m)/C(N,x). The success probability of one trial, including evaluation error, is at least half that value.

For 0≤q≤1, use the following quantity only in the analysis, where each vertex is placed in X independently with probability q.

$$Z_F(q)=\sum_{X\subseteq U} q^{|X|}(1-q)^{N-|X|}\,2^{|X|-m(X)}$$

Group the terms by (x,m). Each binomial probability C(N,x)q^x(1−q)^{N−x} is at most 1, and the number of layers is K≤(n+1)². Thus at least one layer satisfies

$$2^{x-m}c(x,m)/\binom N x\ge Z_F(q)/K.$$

It follows that the minimum, over layers, of the cost divided by the probability of matching the layer is at most K·2^n/Z_F(q). The algorithm samples partitions of fixed size and requires neither q for random sampling nor real-valued optimization.

**Stopping without knowing the witness.** For each path-length partition F, minimize C(N,x)2^{n−x+m}/c(x,m) over layers with c>0. Let B be the ceiling of the maximum of these minima over all F. For empty I, use a single cycle. Compute c by an integer dynamic program that scans each path from its first vertex and tracks the previous selection bit, the number of selected vertices, and the number of internal edges, then convolves the counts across paths. Enumerating multiplicities of lengths ≤√n and lists of lengths >√n gives n^{O(√n)} candidate partitions F. The tables can be discarded one at a time, and the integers have O(n+log n) bits. Thus B can be computed in subexponential time and polynomial space. Run every layer with 2^{n−x+m}≤B, allocating ⌈4B/2^{n−x+m}⌉ independent trials to each. The best layer for the witness is among them.

To choose an exactly uniform x-element subset, sample a rank from the C(N,x) possibilities. Use ⌈log₂ C(N,x)⌉ bits and count an out-of-range draw as an immediate failure. This keeps the worst-case bit time polynomial and reduces the success probability by at most another factor of 2. Thus the false-negative probability for one round is at most exp(−1). Run ⌈ln(1/δ)⌉ rounds and return YES if any evaluation is nonzero. This accounts for the cost across all layers, polynomial identity testing (PIT), random bits, and the stopping budget, with bounded running time even on NO instances.

## 3. Bounds Uniform in the Path Lengths

Set c=q(1−q). Let G_j be the sum of the weights for a path on j vertices, with a factor of 2q for each vertex in X, a factor of 1−q for each vertex in Y, and a factor of 1/2 for each XX edge. The G_j in this section is 2^j times the G_j in the independent verification report. With the previous bit (Y,X) as the state, the two rows of the transfer matrix are (1−q,2q) and (1−q,q). The trace is 1 and the determinant is −c, giving

$$G_0=1,\quad G_1=1+q,\quad G_2=D(q),\qquad G_{j+2}=G_{j+1}+cG_j.$$

The quantity L≥1 satisfies L²=L+c. To check G₂≤LG₁, expand

$$(D-LG_1)(D+(L-1)G_1)=-2q^3(1-q).$$

The second factor is positive. Hence G_j≥D L^{j−2} for j=1,2, and the recurrence with nonnegative coefficients extends the bound to all j≥1 by induction. Similarly, G₀≤2 and G₁≤2L give G_j≤2L^j. These bounds hold without any cutoff on the path length. Summing independently over the choices on each path and multiplying gives, for i>0,

$$Z_F(q)=\prod_j G_{\ell_j}(q)\ \ge\ D(q)^i L(q)^{n-3i}.$$

For i=0, deleting one edge of the cycle gives a path, and the weight of the deleted edge is always 1 or 1/2. Thus the path bounds apply up to constant factors. Substituting these bounds into §2 and optimizing q gives the first branch. For a≥1/3, fix X=V∖I. Exactly 2i cycle edges are incident with I, so m=n−2i and the cost is 2^{i+m}=2^{n−i}. Both bounds absorb the 2^{o(n)} preprocessing time.

**Scope of the asymptotic worst case.** For a single witness, we measure the worst case across structures of the ratio of the cost of one trial to the probability of matching its layer. For i≤n/3 and i>0, take i−1 paths on two vertices and one path of length n−3i+2. For this configuration, Z_F(q)≤2D(q)^{i−1}L(q)^{n−3i+2}. The ratio to the lower bound above is bounded over all q. For i≥n/3, take 3i−n paths on one vertex and n−2i paths on two vertices. Then Z_F=(1+q)^{3i−n}D(q)^{n−2i}, whose maximum is attained at q=1. Both configurations can be realized on a simple cycle by placing these paths between the vertices of I.

For the reverse bound on the exponent of the best layer, let B_x be the mean of 2^{x−m(X)} at fixed size x. The exact-layer gain 2^{x−m}c(x,m)/C(N,x) is at most B_x. Integrating Z_F(q)=Σ_x C(N,x)q^x(1−q)^{N−x}B_x over q∈[0,1] and using the beta integral, obtained by repeated integration by parts, gives Σ_x B_x=(N+1)∫Z_F(q)dq. Thus even the best layer has gain at most (N+1)max_q Z_F. The configurations above attain the lower bound to within the stated exponent. This sharpness applies to the cost analysis for a fixed witness and a fixed layer. A lower bound on the fastest running time for each input is outside its scope. The ranking at finite n can differ. For a=1/4 and n=96, the configuration consisting entirely of three-vertex paths is worse, and at n=192 the ranking of the two configurations reverses. Independent Verification §3

## 4. Comparison with Existing Upper Bounds

The exponent used for comparison is min(1−a,E₀), with E₀=log₂(4/(1+√2)). For a<1/3, the left derivative of the objective at q=1 is negative (D′(1)=0 and L′(1)=−1). Moving slightly to the left increases the objective above its value a at q=1, so E(a)<1−a. For a strict comparison with the general bound E₀, fix the rational value q=0.51774. At a=0.0342, D(q)^171 L(q)^4487>L(1/2)^5000, and D(q)>L(q)^3. Thus the gain at this fixed q increases with a, and the exponent is strictly below both upper bounds throughout 0.0342<a<1/3. The lower endpoint gives a sufficient condition. The numerical crossover is approximately 0.0341614.

| i/n | Hybrid exponent | Comparison exponent |
|---:|---:|---:|
| 0 | 0.728447 | 0.728447 |
| 0.10 | 0.726736 | 0.728447 |
| 0.20 | 0.717359 | 0.728447 |
| 0.25 | 0.707166 | 0.728447 |
| 0.30 | 0.689226 | 0.700000 |
| 1/3 | 2/3 | 2/3 |

To obtain I from the maximum degree Δ, first handle exceptions that can be decided directly, such as disconnected graphs, complete graphs, and odd cycles. A constructive Brooks coloring then yields a color class of at least n/Δ vertices. If necessary, reduce this color class to ceil(n/Δ) vertices. The exponent in Corollary 5.1 of Björklund–Kamat–Kowalik–Zehavi is 1−⌊Δ/2⌋⌈Δ/2⌉/(Δ(Δ−1)). Comparing the hybrid with the better of the general upper bound and this degree-dependent bound, the hybrid is faster for **Δ=11 and 13–29**. At Δ=6, the hybrid base is 1.6491 and the degree-dependent base is 1.6245. At Δ=12, the respective bases are 1.6557 and 1.6555. At Δ=29, the exponents differ by approximately 0.0000025. The theorem applies to graphs supplied with I, while the degree comparison specifies where the maximum degree alone guarantees an improvement. [BKKZ Corollary 5.1](https://arxiv.org/pdf/1501.00563#page=20)

**Disposition of the additional audit.** For the same uniform trial, the single layer specified by the witness and the PIT success probability already suffice to improve on the previous lower bound. Identifying the number of layers used by the budget DP is a separate claim, so both audit points were incorporated. The audit rebuild of 34 modules and 358 theorem declarations used only the three standard axioms. Independent Audit

## 5. An Explicit Lower Bound for One Trial (L)

Index the vertices of the original graph as the disjoint union of I and its complement U. Let n≥3, N=n−i, M=N−i, and C=(N+1)(M+1). For a YES instance, i≤N. Choose x from 0,…,N and m from 0,…,M independently and uniformly. Then choose a uniformly random x-element subset X of U and sample each edge weight independently and uniformly from a finite field of characteristic 2 with at least 2n elements. Use the vertex numbering on X to choose a root, and switch to the closed-walk sum from §1 when |X|≤1. The probability that this trial returns a nonzero value is at least $1/(2(M+1))$. For every X, the witness determines one correct value of m, and PIT succeeds with probability at least 1/2. The Lean theorems from the audit are `uniform_trial_trivial` and `hybrid_first_le_trivial`. To express the detection rate per unit cost, define H for any rational 0≤q≤1 by

$$
 H=\begin{cases}
 D(q)L(q)^{n-2}/4 & (i=0),\\
 D(q)^i L(q)^{n-3i}/2 & (i>0)
 \end{cases}
.
$$

Furthermore, there is a layer (x,m) for which the detection probability in that fixed layer divided by the exponential cost $2^{n-x+m}$ is at least $H/(C2^n)$. The exponentially small quantity is this rate per unit cost. The analysis of the budget B in §2 uses `forest_trial_bound` [L] and the fact that c(x,m) computed by the DP equals the cardinality of the slice [P]. The probability for the exact three-stage uniform sampling and the probability for the fair-bit rank-sampling implementation in §2 differ by the acceptance probability of the latter's rank draw, which counts out-of-range draws as failures. The theorem above gives the exact finite average for the former. HH1.hybrid_trial_success

The fixed layer X=U guarantees detection probability 1/2 at cost $2^N$. In the audit's numerical comparison, with i=round(an), the second expression first exceeded this guarantee at n=43, 69, 375, and 1866 for a=0, 0.1, 0.25, and 0.3, respectively. The comparison is asymptotic.

The inputs to this theorem are the graph and the independent set. The proof constructs i paths from an actual cycle and shows that, for every X, the number of internal edges of the paths with both endpoints in X equals the number of edges of the original cycle with both endpoints in X. For i=0, the proof removes one edge from the cycle and uses the fact that restoring it can reduce the weight by at most a factor of 2. The factor $1/2$ follows from the bound on the fraction of zeros over the finite field. The path lengths, the cycle, a favorable layer, and the PIT success probability require no additional runtime inputs. Path Decomposition, Cycle Endpoints, and Evaluation Guarantees

**Bit cost and space (P).** As in H4, count fair bits, bit arrays, and indices. Use a binary extension field of the smallest degree d=O(log n) for which the field has at least 2n elements and more elements than the interpolation degree. Use schoolbook multiplication and reduction, and compute inverses by exponentiation by repeated squaring, in O(d³) bit operations. For each partition, sample up to O(n³) coordinates indexed by edge, dummy label, and direction at the root once, and share them across all evaluations for that partition. For one mask and one interpolation point, the transfers indexed by start vertex, end vertex, and number of internal steps, including the scans over candidate predecessors, take O(n⁴) field operations. Elimination takes O(n³). There are O(n²) interpolation points. The weights of the linear combination that extracts the coefficient can be prepared in polynomial time and space even by expanding the product incrementally for each point. Thus one trial in a fixed layer takes $2^{n-x+m}\operatorname{poly}(n)$ bit time and polynomially many bits of workspace. For small X, the closed-walk computation uses a length-n transfer for each mask. The finite sum in Lean specifies the value of this computation. The transfer itself is implemented separately.

In one round, allocating $\lceil4B/T\rceil$ trials to a layer of cost $T=2^{n-x+m}≤B$ gives a total cost for that layer of at most 5B in the exponential part. Including the integer DP from §2 and the sequential processing of path-length partitions, one round takes $2^{o(n)}+5CB\operatorname{poly}(n)$ bit time. Use fresh randomness in each round and discard the previous round's tables. The number of rounds and the workspace needed to keep the false-negative probability at most δ are as in §2. Verification of the implementation with cost accounting, from the bit strings through to the actual evaluator, remains open.
