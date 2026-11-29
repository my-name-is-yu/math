# Multiple operand pairs after a quadratic prefix

Let the first t AND gates all have degree at most two. Each of the next h AND gates may use any two affine combinations of the inputs and the **first t** gate values. The output may be any simultaneous family of quadratic readouts of the t+h gates. Write s=t+h and let ρ be the dimension of the span of the parts of degree at least three of the gate values.

* For t≤2 every such readout family has Q≤s.
* For t=3 every such family has Q≤s+1.
* For s≤8 and ρ≥2 every such family has Q≤s+1, in any number of input variables.

In the third statement an optimal unrestricted circuit of this shape would give Q−M≤1. The bound compares with the length of the displayed circuit when optimality is unknown. High gates used as operands in the suffix fall outside the hypotheses. All three deductions have level P.

## Covering prefix products by coordinate monomials

Flatten the prefix while keeping all of its values simultaneously available, using the [all-arity flattening theorem](../../rank-one-budget/vendor/Flatten.lean). Suppose some linear coordinate system has e coordinate monomials of degree two whose span contains the quadratic parts of the resulting affine products. Compute those e products. Each suffix gate has the form (L+A)(R+B), where L,R are affine and A,B are sums of the e coordinate monomials. In the squarefree polynomial representation in those coordinates, each term of AR, LB or AB is a monomial with support containing an old edge. If its degree is at most two, it equals that edge. Hence the degree-at-most-two part of the gate costs just LR plus an XOR of available edges. Taking these parts preserves every quadratic readout by linearity. This supplies a single circuit of length e+h.

A nonzero affine product has as quadratic symbol the exterior product of the two linear parts of its factors. Its two-dimensional factor plane determines this symbol. A pair of planes admits a common basis adapted to their intersection, so two prefix blades require at most two coordinate edges. This includes repeated and zero blades.

For three planes the following gives at most four edges.

* If any two planes U,V are disjoint, consider the third plane W and the direct sum U+V. If W meets that sum in zero, take the six basis factors. If the intersection has dimension one, write its generator as u+v, with u in U and v in V. Include each nonzero component in the respective plane basis, and choose a basis vector z of W outside the sum. The third blade is the sum of at most two edges from (u+v)∧z.
* If W is contained in U+V, consider its two projections. If both have rank two, take a basis a+c,b+d of W with a,b a basis of U and c,d a basis of V. The union of edges of the three symbols is ab, cd, ad, bc. If the projection ranks are two and one, choose basis a+c,b with c generating the rank-one projection. There are at most three edges including the initial two. Ranks one and one make W the direct sum of the two image lines. A zero projection makes W coincide with one of the initial planes.
* If the planes meet pairwise and have no common line, the third plane is spanned by its two different lines of intersection with the first two and lies in their three-dimensional sum. Three coordinates have just three edges. If all planes contain a common line, the quotient directions of the three planes are either independent, giving three coordinate edges incident to that line, or their total support has dimension at most three.

All coordinate choices can be extended to the full input space. Affine remainders from changes of coordinates enter L,R.

## At most four parallel products with at least two high directions

Let K be the kernel of the linear map sending an h-bit word to the high part of its selected suffix gates. The prefix and any basis of the returns indexed by K generate all quadratic readouts. A return of Hamming weight k costs at most k additional affine products over the prefix. To prove this, independently complement the two inputs of each selected product with independent uniform bits. On each input assignment their complemented parity has mean (1−2⁻ᵏ)/2, so some choices give a Boolean function of at most this relative weight. The correction from complements is a sum of supplied quadratic factors and an affine constant. The complemented function is therefore still quadratic. The [weight theorem](../../rank-one-budget/CLAIMS.md) implements it with at most k affine products.

For h≤4 and ρ≥2 the dimension of K is at most two. Dimension zero costs nothing and a single return costs at most h. In dimension two the sum of the Hamming weights of the three nonzero words is at most 2h, since each active coordinate occurs twice. The two lightest are a basis, of total weight at most ⌊4h/3⌋≤h+1. This proves the third claim when t≥4. The coordinate proof covers t≤3.

More generally if k=h−ρ≥1, the same argument bounds Q by t+⌊kh·2^(k−1)/(2^k−1)⌋ for this parallel suffix. In a uniformly random ordered basis each basis vector is uniform among nonzero kernel elements. An active coordinate occurs in 2^(k−1) of them. Some basis thus has total weight at most the displayed additional count.

## Reproducible seven- and eight-input constructions

Use u=ab, v=cd and w=(a+c)(b+d) as the prefix, and put P=u+v, Q₀=u+w, R=w. The three operand symbols P,Q₀,R are independent. On seven inputs the three anchor gates are

    A = (P+e)(Q₀+f)
    B = (P+e)(R+g)
    C = (P+e)(Q₀+R+f+g).

They obey A+B=C. The first two high parts are independent. All three operand pencils are different. For each class take every translation of the two operands by homogeneous linear input forms that preserves its high part. Constant translations only add available prefix and affine wires. Select two distinct rows from class A, two from B and one from C. On eight inputs replace B by (P+h)(R+g), use classes A,B alone, and select three distinct rows from A and two from B.

| Inputs | Sizes in the selected classes | Eight-gate selections | Quadratic span dimension 5 | Quadratic span dimension 6 |
|---:|---|---:|---:|---:|
| 7 | 2, 2, 1 | 230,400 | 3,600 | 226,800 |
| 8 | 3, 2 | 67,200 | 0 | 67,200 |

Each count is over selections of labeled gates. Reduced row echelon forms give 177,120 distinct output spaces on seven inputs (1,260 of dimension five and 175,860 of dimension six), and 7,860 on eight inputs, all of dimension six. The dimension is that of all simultaneous quadratic readouts modulo affine functions. Each selection has high rank two and one flat circuit of at most nine products for all of these readouts. These are finite statements of level C. The eight-input cost classification below also accounts for unrestricted histories of other shapes.

The [coefficient table](charts.json) stores the common prefix and four coordinate products (ab,ad,bc,cd) as pairs of linear masks in variable order a,b,… . In each class a row [I,J,L,S,D] specifies a general gate with operands I,J in the order inputs, u,v,w. The corresponding flat gate has input masks L,S. Adding the edge subset D to the flat gate reproduces the general gate up to its class's common high part. Thus the same parity selection on the flat gates, with the indicated edge corrections, realizes every quadratic readout. Pick just the five required rows. Recovered prefix masks on the four edges are 1,8,15.

The [constructor](generate_chart.py) multiplies sets of ANF monomials. The [standalone checker](verify_charts.py) instead evaluates every mask on all 128 or 256 assignments, independently identifies the high parts by Boolean Möbius inversion, checks every pair of input shifts including those outside the four-coordinate core, and enumerates every five-row selection in the stated domains. From this directory run

```sh
python3 -B generate_chart.py | cmp - charts.json
python3 -B verify_charts.py
```

## An eight-input map attaining the allowance at high rank two

Choose zero-based rows (1,15,2) from the eight-input class A and (8,12) from B in table order. Call the five selected products g₁,…,g₅. The six outputs are u,v,w,g₁+g₂,g₁+g₃,g₄+g₅. For this map **M=8 and Q=9**. Thus even a minimum circuit with high rank two and two different operand pencils can have a one-product loss. Its ratio M/Q is 8/9. [Literal coefficient tables](eight-six-outputs.json)

Let S be the six-dimensional output space modulo affine functions and D the span of the first three core symbols. Write A for the full affine space in the following proof. The direct circuit checker evaluates all eight unrestricted gates and all nine flat products on all 256 inputs. In lexicographic pair order the six quadratic coefficient words are 1, 8192, 8325, 828809, 280478, 196679. Among the 10,795 possible nonzero affine-product symbols the ones in S span exactly D. If eight flat products covered S, their images modulo S would span at most two dimensions. A line must have enough internal and external blades to span seven dimensions. A plane must span eight and therefore needs at least five external blades in its three nonzero cosets. Some coset must contain at least two. The checker takes every multiply occupied coset and every other occupied coset as generators, also including their sum. It checks that each candidate line and plane fails the required rank. Empty and singly occupied lines fail by the internal rank of three. This proves Q=9 using semantic flattening. [Cube and quotient checker](verify_eight.py)

Suppose seven unrestricted gates sufficed. Fewer than seven would require all gate directions to lie in S, hence semantic flattening would give Q≤6. With seven independent gates and Q=9 the full quadratic wire space is A+S and the high rank is one. Its first high gate must have at least three earlier quadratic gates. Indeed, the [light representative argument](../STRUCTURE.md#one-higher-degree-direction) for a prefix of at most two quadratic products pays one affine product for the first high gate and puts its remaining high part on a set of weight strictly below 1/4. Every later gate then costs at most one affine product regardless of the remaining circuit length. This would give Q≤7. On the other hand the rank-one bound Q≤7+b−2 implies at least four high gates from low operands. Thus the first three gates are quadratic and the last four are all products of low operands with high output. The first three span exactly A+D together with A, since they flatten successively to three independent blades in S.

Consider the product of two functions in A+S modulo A+S. Its residue depends only on the plane spanned by the factors modulo constants. Complementing a factor adds a low wire, and the identity x(x+y)=xy+x handles basis changes. Dependent factors modulo constants can produce only a low wire. Each of the four high products must belong to the same coset modulo A+S. Indeed their pairwise sums are quadratic readouts of the seven gates. The first product has both operands in A+D. The finite test enumerates all 698,027 factor planes in (A+D)/⟨1⟩, giving 643,072 residues. Across all 44,731,051 factor planes in (A+S)/⟨1⟩, the only planes having one of those residues are the original 698,027. Hence every one of the four gates uses operands already in A+D. The three-prefix parallel bound would give Q≤8, contradicting the nine-product lower bound. This proves M=8. The two cost equalities use level-P deductions from the finite certificates, with level-C gate evaluations, ranks and residue counts. [Exhaustive operand-plane verifier](verify_eight_barrier.cpp)

From this directory run

```sh
python3 -B generate_chart.py --selected | cmp - eight-six-outputs.json
python3 -B verify_eight.py
c++ -O3 -std=c++20 verify_eight_barrier.cpp -o /tmp/eight-barrier
/tmp/eight-barrier
```

## Comparing the optima for all 67,200 eight-input selections

Translate class A by one of its sixteen shifts by adding the left and right shift forms to the inputs e,f. Translate class B independently by changing h,g. These are invertible substitutions because each added form uses only a,b,c,d, and neither of the two tail pairs appears in the other class. In the order of the coefficient table a translation by row k takes row i to row i XOR k. For class A the three pairwise index differences form the nonzero vectors of a two-plane. Some translation takes its three indices to 0,a,b with a,b the two smallest differences. Each of the 35 planes accounts for 16 triples. Class B has 15 possible nonzero differences c, each accounting for eight pairs that are translates of (0,c). Thus all 525 normalized parameters represent 128 labeled selections each. These substitutions preserve both complexity measures and the full quadratic readout space up to invertible transport.

| Flat cost | Essential input count | Parameters | Selections |
|---|---:|---:|---:|
| Q≤8 | 7 | 105 | 13,440 |
| Q≤8 | 8 | 324 | 41,472 |
| Q=9 | 8 | 96 | 12,288 |

The [certificate](eight-covers.jsonl) has one row for each (a,b,c). For a positive cover it gives the flat gates and six readout masks on the input bits followed by the gates. The outputs are u,v,w and the A-row differences (0,a) and (0,b) and the B-row difference (0,c). Every literal cover is checked at all 256 assignments. A null record invokes the independent lower test below. The nine-product upper bound for these records is the four coordinate edges and the five individually corrected products from the master chart.

For a putative eight-product cover of S, its quotient labels modulo S span at most two dimensions. The internal blades in each lower test span D. For each occupied nonzero label i keep a representative rᵢ and the span Eᵢ in S/D of its differences with the other blades of the same label. For a line the obtainable subspace in S/D is Eᵢ. For a plane add all its occupied Eᵢ, and add the class of rᵢ+rⱼ+rₖ if all three labels i,j,k occur. These generate exactly the kernel of the quotient labels modulo D because every same-label pair and the unique three-label parity relation have been included. If the resulting dimension were three, either some Eᵢ has dimension at least two or at least two Eᵢ are nonzero. In the first case check every plane generated by i and another occupied label. In the second case check planes generated by distinct labels with nonzero Eᵢ. The standalone checker uses this rule for every null record, independently recomputing all 10,795 blades from the cube, their quotient classes and the common radical of the six polar matrices.

All 12,288 selections with Q=9 also have M=8. Indeed the output dimension is six, and a seven-gate circuit would have high rank at most one. A high rank of zero gives Q≤7 while [seven-gate localization](../SEVEN-GATE-LOCALIZATION.md) excludes high rank one at essential input count eight and Q≥9. For the other selections, a realization in six gates would force Q=M=6 by dimension, and M≥7 with Q≤8 gives M/Q≥7/8. Consequently **all 67,200 selections satisfy Q−M≤1 and M/Q≥7/8**, including the possibility of a different minimum general circuit. The certificate and exhaustive normalization checks have level C. The deduction for M and the ratio uses the level-P localization theorem. The following section treats the seven-input selections.

From this directory run

```sh
python3 -B verify_eight_covers.py
c++ -O3 -std=c++20 cover_chart.cpp -o /tmp/cover-chart
python3 -B generate_eight_covers.py /tmp/cover-chart | cmp - eight-covers.jsonl
```

The [constructor](cover_chart.cpp) looks for bases of covering spaces in quadratic coefficient coordinates. Its [driver](generate_eight_covers.py) derives literal masks from monomials. The [independent verifier](verify_eight_covers.py) checks positive tables on truth vectors, lower certificates by the three-dimensional difference-space test, and every index triple, index pair and shift transport.

## Comparing the optima for all 230,400 seven-input selections

**Necessary prefix for dimension six (P).** If a six-dimensional quadratic output space S has M=7 and Q≥9, its internal blades span exactly three dimensions. The joint support of those blades has dimension at least five. In particular, three independent blades supported on four coordinates already preclude these costs.

Indeed the high rank of a minimum seven-gate history is one, since its quadratic kernel has dimension at least six and a quadratic history would transfer. The [seven-gate localization proof](../SEVEN-GATE-LOCALIZATION.md) gives a quadratic prefix of three gates followed by four births. The three independent flattened prefix blades and three rank-four differences of birth gates generate the entire output space S modulo affine functions. If S contains four independent blades, extend those four to a basis with at most two of the rank-at-most-four words in S. Each costs at most two flat products, giving Q≤8. The prefix must therefore span all internal blades. If their joint support uses at most four coordinates, the two operands of the first birth add at most two more linear coordinates. The high coset has a representative on these at most six coordinates, so every birth cell is supported there by the coset-leader lemma. All prefix symbols also lie in that space. This gives essential arity at most six, contradicting the seven essential inputs required by localization.

Every six-dimensional selection in the seven-input chart contains the three independent core blades u,v,w on four coordinates. The displayed simultaneous flat cost is at most nine. If Q=9 the necessary-prefix result forces M=8: dimension excludes M<6, a six-gate history would be quadratic, and the displayed general history has length eight. If Q≤8, then either M≥7 or M=Q=6.

For the five-dimensional selections one invertible substitution sends the selected class-C row to its anchor. For each of its sixteen shifts the left offset t uniquely determines right offsets m,n,s in classes A,B,C, all on the four core coordinates, with s=m+n. Substitute e+t, f+m, g+n for e,f,g. This permutes the rows in all three classes and sends the specified singleton to row zero. Consequently the 120² choices of unordered pairs in A and B and singleton zero in C give 14,400 parameters with 16 labeled selections apiece. The independent checker verifies the literal row permutations. It computes three dimensions for each parameter, namely the full output dimension, the span of the words of polar rank at most two, and the span of those of rank at most four. The 225 dimension-five parameters have triples (5,3,5) and (5,4,5) with respective multiplicities 174 and 51. Thus three independent internal blades extend to a basis using two words of rank at most four, and Q≤7. Either M≥6 or M=Q=5.

These deductions prove **Q−M≤1 and M/Q≥6/7 for all 230,400 seven-input selections**. The cost implication has level P and the finite polar-rank counts and parameter coverage have level C. Individual optimal values of the seven-input selections were not required. Run the [profile and substitution checker](verify_seven_profiles.py) with `python3 -B verify_seven_profiles.py`.
