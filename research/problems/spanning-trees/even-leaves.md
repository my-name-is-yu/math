# Weighted Sum of Trees with an Even Number of Leaves

## The Tree That Remains After Removing Specified Leaves

Let τ(G) be the sum, over all spanning trees, of the products of their edge weights. Let τ_S be the same sum restricted to spanning trees in which every vertex in S is a leaf. Vertices outside S may also be leaves. For n≥3 and S⊊V, we have

$$
\tau_S=\tau(G-S)\prod_{s\in S}\left(\sum_{u\notin S}w_{su}\right).
$$

If a tree edge joins two specified leaves, those two vertices constitute the entire tree. Thus, for n≥3, the neighbor of each specified leaf lies in the complement of S. Removing the specified leaves leaves a spanning tree of the complement. Conversely, the remaining tree and the choice of neighbor for each specified leaf uniquely determine the original tree. For parallel edges, sum the weights of the available attachment edges. If S=V, then τ_S=0. Under the definition of a leaf as a vertex of degree 1, a one-vertex tree has no leaves and a two-vertex tree has two leaves. In both cases, all spanning trees are counted. Selvam–Zhang–Van den Broeck have already treated specified leaves and inclusion–exclusion over leaf sets. [*Mixtures of All Trees*, Appendix, Lemma 4 and Corollary 1](https://starai.cs.ucla.edu/papers/SelvamAISTATS23.pdf)

If ℓ is the number of leaves of a tree T, the indicator that ℓ is even is (1+(1−2)^ℓ)/2. Applying the binomial theorem and summing over the trees gives

$$
 E(G)\equiv\tau(G)+\sum_{1\le |S|\le K}(-1)^{|S|}2^{|S|-1}\tau_S\pmod {2^K}.
$$

In particular, **modulo 4 the formula is τ(G)−∑ᵥτ_{v}+2∑_{u<v}τ_{u,v}**. The original permanent expansion uses t<K. Here the sum must extend through |S|≤K because extracting the evenness indicator in the integer identity involves one division by 2. The implementation requires no division by 2. Even for K=1, the parity of the total number of spanning trees is generally insufficient. A four-vertex star has one spanning tree and none with an even number of leaves.

The algorithm enumerates the sets S in order of size. For each S, it multiplies a cofactor of the Laplacian **recomputed from the induced graph G−S** by the attachment-weight factor above and adds the result. Using the corresponding principal submatrix of the original Laplacian would leave contributions from edges to deleted vertices in the degrees. Once a root is chosen arbitrarily in the complement, each undirected tree corresponds to exactly one parent map directed toward the root. For a one-vertex graph, the cofactor is the empty determinant, which equals 1. The same formula applies when the complement is disconnected. Each evaluation uses O(n³) arithmetic operations via exact fraction-free integer elimination, with polynomially bounded bit lengths. The total is therefore O(n³∑_{t≤min(K,n)} C(n,t)) arithmetic operations, and the bit complexity is also polynomial for fixed K. The algorithm requires no division by nonunits modulo 2^K. [Chaiken, the all-minors matrix-tree theorem](https://doi.org/10.1137/0603033)

**The same formula applies to crossing pairs.** Given an input set H of pairs of edges, count trees that contain both edges of an even number of these pairs. For a selected set F of pairs, the edge constraint is determined by the **union U of all edges in those pairs**. If U contains a cycle, the specified sum is 0. If U is a forest, the sum is w(U)τ(G/U). Retain parallel edges after contraction. Substituting these specified sums for τ_S in the formula above gives, modulo 4, the sum over all trees minus the sum of the single-pair specified sums, plus twice the sum of the specified sums for two distinct pairs. When two pairs share an edge, its weight is included only once.

**An example using the original sign correction unchanged.** Assign one of three colors independently to each crossing pair present in a tree. The resulting count is Z=∑_T 3^{h(T)}, where h(T) is the number of pairs present in T. Give the three colors signs +,+,−. The signs sum to 1 for each tree, so the total signed sum is τ(G). Modulo 4, Z≡τ(G)+2∑ₑτₑ, and modulo 2^K, Z≡∑_{|F|<K}2^{|F|}τ_F. This follows by expanding 3^h=(1+2)^h, and the colored spanning trees satisfy all three conditions (a)(b)(c) as stated. Counting trees with an even number of leaves is a variant that uses the same specified sums to select the even part.

**Other fixed residue classes.** Fix Q=2^d and sum z^ℓ in R=(ℤ/2^K)[z]/(z^Q−1). In the basis 1,z,…,z^{Q−1}, the coefficient of z^r gives the sum for ℓ≡r (mod Q). Since (z−1)^Q lies in 2R, we have (z−1)^{QK}=0. Expanding z^ℓ=(1+(z−1))^ℓ for each tree gives all residue classes using the same specified sums τ_S with |S|<QK. This corollary is stated in prose. Specifying exactly two leaves selects undirected Hamiltonian paths. A fixed Q cannot express this exact requirement as the number of vertices grows.
