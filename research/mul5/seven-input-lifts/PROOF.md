# Transfer up to six ANDs on seven inputs

Let $A$ be the affine functions on the Boolean cube. All dimensions of wire spaces below are modulo $A$. Let $T$ be the span of the quadratic parts of three outputs. Assume that all seven nonzero words of $T$ have alternating polar rank six. If an unrestricted circuit of $k\le6$ ANDs computes these outputs, products of affine inputs suffice with at most $k$ ANDs.

## Four fiber indicators and their costs

For $z=(p+aH)(q+bH)+cH$ of degree at most two, with $p,q$ available quadratic wires and $a,b,c$ bits, consider $z,z+p,z+q,z+p+q+1$. All differ from the required return by available wires. At each point their ordinary integer sum is at most $1+2H$, by the checked bit identity. When $H=0$ they partition the point. Here and below $|f|$ counts ones on 128 inputs.

- If $|H|<32$, one of the four corrections has weight below 48. Its homogeneous shadow is the shadow of one affine product. Affine output terms are free, so one product supplies the new direction.
- If $|H|\le32$, one correction has weight at most 48, and two affine products suffice.
- If the high representative is the product of two available quadratic factors, its four fiber indicators represent the same high class modulo old wires. One has weight at most 32. For a return using this high direction as a factor, the cost is at most one. To see this, use $P^2=P$ to make just one factor high and replace the other by its complement if the output needs a high correction. This leaves a quadratic return of the form $(p+H)q$ modulo an old quadratic. For constant $q$ there is no new quadratic direction. Otherwise choose a point with $q=0$. If some birth fiber is light, the first item applies. If all four fibers have weight 32, take the fiber containing that point as $H$, adjusting $p$ by an old wire. The integer sum is now bounded by $1+2Hq$, with $|Hq|<32$.

The verifier checks both bit identities and enumerates all $2^{21}$ homogeneous quadratics on seven inputs. It generates the one-product shadows and all sums of two such shadows. For each shadow outside the one-product set it checks both polarities of all 128 linear corrections against the two weight thresholds. This also proves flat simulation of any all-quadratic prefix, gate by gate. For a quadratic product of old quadratic wires take $H=0$. The chosen affordable product and the old wires span exactly the original enlarged space. [Weight and prefix checker](one_direction.cpp)

## Allowing one high direction

Discard redundant gates by substituting an earlier affine combination at all later occurrences. Let $d$ be the first product. It has polar rank two, so $d\notin T$. If the high projection of the final wire space has rank one, write it as a quadratic space together with the first high wire $H$. Every subsequent gate returns one new quadratic wire after adding zero or one copy of $H$.

At the birth, we may spend one gate on an affine product $D$. If $H+A+\langle\text{prefix},D\rangle$ has a representative of weight below 32, keep this representative as a *symbolic* high direction. The new flat circuit materializes the prefix and $D$. The first weight bound then materializes each subsequent quadratic direction for one gate. This induction also handles circuits which use prior high wires as factors.

For birth at gate two the prefix is $ab$. For birth at gate three the two independent decomposable shadows have factor planes either meeting in a line or disjoint. An invertible input change gives $ab,ac$ or $ab,cd$ modulo affine functions. The prefix checker tries all factor planes, all old corrections and a paid affine product from the linear parts of each possible basis of the factor plane. It finds a light representative in every case. For birth with at most one following gate, the birth itself and the possible last gate already pay for the two-product bound.

There remains birth at gate four followed by two further gates. The final quadratic wire space has dimension at most five. Three independent flat prefix products therefore span a space meeting $T$ nontrivially. A rank-six word in this intersection must use all three products and their six factors must be linearly independent. Consequently the prefix can be written $ab,cd,ef$ in distinct coordinates. The seventh input stays free.

For a birth without a paid light representative in the tested choices, examine the first return.

1. If it uses the high wire in a factor, the feedback bound above pays for one product. If its factors and product are all quadratic, prefix flattening pays for one.
2. Otherwise the birth and the next gate are products of prefix wires with the same higher part. They can be interchanged. If either admits a paid light representative, process it as the birth. This spends at most three affine products on the complete suffix.
3. For the remaining pair, the checker groups the products by their **full** degree-three-and-higher ANF, removes the three prefix quadratic coordinates, and tests every distinct pair of remaining quadratic shadows. In all 21,600 pairs the difference is an affine product modulo the prefix. Equal shadows add no new direction. Pay one gate for this return.

After paying one for a first return, the birth slot is still available. Keep a birth representative of weight at most 32 as the symbolic high wire. The last return costs at most two, even if it uses the new quadratic wire. The whole circuit therefore costs at most six. [Collision checker](one_direction.cpp)

## Allowing two high directions

Let $W$ be the final wire space. Its dimension is at most six and its quadratic kernel contains $T+\langle d\rangle$, of dimension four. Thus two independent higher parts force six independent ANDs, with quadratic kernel exactly $T+\langle d\rangle$. Three high directions are impossible. The second gate must be high. Otherwise two independent flat products span a plane in the kernel, and this plane meets $T$ in a nonzero sum of at most two products, of rank at most four.

Normalize the first gate to $x_0x_1$. For each new gate write each factor as an input-linear part plus a combination of earlier gates. Constants in a factor change the product only by old wires. If $r$ input coordinates already occur in the prefix, the two input-linear parts introduce zero, one or two directions modulo their span.

- With zero fresh directions enumerate all two-dimensional factor planes in the old wires. Replacing a factor by the sum of both changes the product by an old wire.
- With one fresh direction, a factor change makes the other factor old. Extend the fixed coordinates by the entire new input-linear form. Its old **nonlinear** summand is still enumerated.
- With two fresh directions, extend by both input-linear forms, retaining both nonlinear summands. Complete these independent coordinates to a basis of the seven input-linear forms.

An input change fixing all earlier coordinates preserves the prefix and the rank condition on $T$. The checker tries all ordered seven-bit input-linear parts to verify the dimension and the independence of each prescribed extension. The truth identities justify the factor changes with constants. At every stage a new wire can be replaced by itself plus affine terms and older wires. This preserves the accessible wire space for all later gates. [Normalization checker](verify_normalization.py)

The second gate gives seven normalized high states. The third gate either already supplies a rank-six target or introduces the second high direction. For the first alternative try every possible combination with earlier gates that removes its higher part. None reaches rank six. The other alternative leaves 1,803 ordered states. For each subsequent product, try all four choices of correction by the two high wires. If its higher part cancels, the new word is determined up to affine functions, $d$, and earlier target directions. Try both $d$ corrections, require rank six for every combination with the earlier target words, and keep one representative modulo their span. Gate four yields 1,938 first returns. Gate five yields zero second returns. There is no six-gate circuit with two high directions under these hypotheses. [Primary checker](two_directions.cpp)

A second checker reads the 1,938 four-gate records. At gate five it enumerates all 2,047 nonzero first-factor masks on **all seven inputs** and four stored wires. For each, it solves the linear equations on the second factor that make its product high part cancel. This checker multiplies ANF monomials by union of their variable sets. It uses its own elimination and rank calculation. Its independence starts with the supplied four-gate records. [Independent fifth-gate checker](audit_fifth.cpp)

## Direct lower bound for the eight exceptional slopes

For six affine products, put their output coefficient columns in $\mathbf F_2^3$. Pad with zero columns to accommodate fewer products. Every nonzero combination of output rows uses at least three products, since each product has polar rank at most two. Exhaustion of the multisets of six columns leaves seven profiles, each with six distinct nonzero columns. In particular five products cannot suffice.

For each profile choose two distinct output words of coefficient weight three. Their supports overlap in one product, leaving one product outside the union. In a three-product representation of a rank-six word, its three factor planes span its six-dimensional polar image. Enumerate all 651 two-planes in that image and all triples of blades that sum to the word. There are 1,120 unordered decompositions. Join the two lists on their shared blade in every allocation to the product indices. A third independent row using the missing index fixes that last blade. Direct membership in all 2,667 seven-input blades rules out every candidate in each exceptional case. This check imposes no restriction at $z=0$ on putative circuits or on gate order. The preceding transfer result gives the unrestricted lower bound. [Direct seven-input verifier](verify_lifts.py)
