# Expansion of the Sign of a Permutation in Terms of Partial Matchings

Order the rows as 1,…,N. Set Iᵢⱼ(σ)=[σ(i)>σ(j)] (i<j). Let M be a partial matching whose edges are unordered and unlabeled, with each edge written as (i,j) with i<j. Let cr(M) count the pairs of edges (i,j),(k,l) with i<k<j<l. The results below include the empty matching, N=0, odd N, and characteristic 2.

$$
ε(M)=(-1)^{\mathrm{cr}(M)+\sum_{(i,j)\in M}(j-i-1)},\qquad
\operatorname{sgn}(σ)=\sum_M(-2)^{|M|} ε(M)\prod_{(i,j)\in M} I_{ij}(σ).
$$

$$
D_M(A)=\sum_{σ:\ M\subseteq\mathrm{Inv}(σ)}\operatorname{sgn}(σ)\prod_i A_{iσ(i)},\qquad
\operatorname{per}(A)=\sum_M (-2)^{|M|} ε(M) D_M(A).
$$

If 2ᴷ=0, it suffices to sum over |M|<K. Every matching satisfies 2|M|≤N, and the formulas require no division. Let S₀ be the alternating matrix with all entries above the diagonal equal to 1, and let I be the alternating matrix with entries Iᵢⱼ above the diagonal. Then sgn(σ)=Pf(S₀−2I). For odd N, append a fixed vertex larger than all the others and set every entry above the diagonal in its column to 1. All principal Pfaffians of even-order S₀ are 1, including the empty Pfaffian. Removing a prescribed edge e=(i,j) contributes the factor (−1)^{j−i−1}. The sign reverses whenever exactly one endpoint of a previously removed edge lies strictly between the endpoints of another prescribed edge. This accounts for the crossing factor in ε. The Lean proof expands along the smallest row index and also establishes the bijection with the set of unlabeled matchings. The explicit matching theorem, Pfaffian cofactor expansion, and bijection with matchings

More generally, for an arbitrary perturbation X specified by its entries above the diagonal, we proved **Pf(S₀+X)=Σ_M ε(M)∏_{e∈M}X_e** in Lean. The X_e can be taken to be independent formal variables. For odd N, set the perturbation to 0 on every edge incident to the auxiliary vertex. An intermediate lemma for an independent proof is the anticommutation relation δ_wδ_g=−δ_gδ_w for the operator δ_w F(s)=Σ_{b∈s}(−1)^{rank_s b}w(b)F(s−b), which deletes one vertex at a time from a set s. Ranks start at 0. Decomposing the partial matching sum Q associated with X according to the smallest vertex gives δ₁Q(s)=0 when |s| is even and δ₁Q(s)=Q(s) when |s| is odd. This relation determines the Pfaffian sign for completing the matching on the remaining vertices. Lean also establishes, for arbitrary u, the identity obtained by substituting Xᵢⱼ=−uIᵢⱼ, multiplying by the signed monomials, and summing. All coefficients of the perturbation expansion

**Relation to the earlier expansion.** Set Bₜ(σ)=C(inv(σ),t) and Cₜ(σ)=Σ_{|M|=t} ε(M)[M⊆Inv(σ)]. Over the integers, Σ(−2)ᵗBₜ=Σ(−2)ᵗCₜ. Multiplying by the signed monomials and summing gives the permanent on both sides. There is no rule that expresses each Bₜ using matching indicators alone. For N=3, the full list of matching indicators is 1,I₁₂,I₁₃,I₂₃. If B₂ were a rational linear combination of these indicators, evaluating at 123,213,132 would force the coefficients of the constant term, I₁₂, and I₂₃ to be 0, and evaluating at 231 would force the coefficient of I₁₃ to be 1. At 321, however, B₂=3. Even the new first-order coefficient is not determined by the inversion count alone. Both 2143 and 2314 have two inversions, while their C₁ values are 2 and 0, respectively. Modulo 8, −2(−1)^{j−i−1}≡−2+4(j−i−1) and 4ε(M)≡4, recovering the expression from cycle 31. Lean proof of the impossibility result for the earlier expansion
