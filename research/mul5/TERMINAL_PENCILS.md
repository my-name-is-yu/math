# Lower bounds for two-form projections and output flags

For an unrestricted circuit computing a quadratic output space W of dimension d, let H range over all hyperplanes of W. Every circuit for W computes each H. Furthermore, a nonempty circuit always computes at least one such H before its last AND. Write each output as a free affine combination of the gates. The coefficients on the last gate define a functional on W after fixing a basis of readouts. Its kernel is a hyperplane if the functional is nonzero. If it vanishes, choose any hyperplane. Consequently lower bounds on the smaller subspaces give

    B(W) = max(max_H B(H), 1 + min_H B(H)).

For two independent forms f,g let Q₀,Q₁,Q₂ denote the alternating polar matrices of f,g,f+g. Their half-ranks are r₀,r₁,r₂. The Mirwald–Schnorr two-output theorem allows affine-product circuits at optimal unrestricted cost. In a flat representation each nonzero readout column is active in exactly two of the three scalar words. Split the columns into three groups with sizes s₀₁,s₁₂,s₂₀, and write wᵢ for the number of active products in word i. Then wᵢ≥rᵢ. If wᵢ=rᵢ, its rank-2rᵢ alternating matrix is the sum of rᵢ rank-two blades. The support planes of these blades form a direct sum equal to the image Iᵢ of Qᵢ. The natural nondegenerate inverse alternating form on Iᵢ is the orthogonal direct sum of the inverse forms on those planes. Indeed, in coordinates adapted to the direct-sum planes Qᵢ has independent 2-by-2 alternating blocks and is zero on the complement.

When words i and j are both saturated, their common group spans a 2sᵢⱼ-dimensional subspace of Iᵢ∩Iⱼ on which both inverse forms are nondegenerate. Thus twice the group size is bounded by the rank of **each** inverse form restricted to Iᵢ∩Iⱼ. A preimage u′ with Qᵢu′=u computes the inverse alternating pairing at u,v as u′·v. The answer is independent of the choice of preimage because v belongs to Iᵢ. The verifier obtains the images, preimages and Gram ranks directly in ten-bit coordinates.

For the lower bound at a pair, test increasing totals and all allocations to the three groups. The first total passing the necessary conditions is a lower bound. For each of the six terminal columns the verifier then enumerates every subspace of its eight-dimensional annihilator. It indexes the distinct binary RREF matrices directly, checks the Gaussian binomial counts in each dimension, and applies the hyperplane recurrence to every nonzero functional in each subspace. In all six cases the projected unrestricted cost is at least eleven. Since the projected outputs are already available before the final AND of the original circuit, the six columns cannot be terminal in any eleven-gate realization of Mul₅. The six polynomial masks are 151, 233, 302, 315, 441, 466. They are disjoint from both field lists.

An independent discovery implementation ran the recurrence on all subspaces of the full nine-dimensional output space, using two five-dimensional Hankel blocks for the pair test. It gave projected bound eleven for 96 columns, including the 90 quintic multiples, and ten for the other 415. The verifier here takes no tables from that implementation. The six-column result relies on the published two-output transfer theorem. The 66-column quartic-family exclusion separately relies on the GF(16) general lower bound with its written schedule reduction. No part proves the unrestricted lower bound twelve for all columns.

```sh
c++ -O3 -std=c++20 verify_terminal_pencils.cpp -o /tmp/mul5-terminal-pencils
/tmp/mul5-terminal-pencils
python3 -B audit/verify_terminal_sets.py
```

The six projections replayed in 5.5 seconds after compilation. The field lists and all 930 two-dimensional subspaces of the six field-output spaces took about 0.01 seconds. [Mirwald–Schnorr, §4, two-output transfer](https://doi.org/10.1016/0304-3975(92)90235-8)
