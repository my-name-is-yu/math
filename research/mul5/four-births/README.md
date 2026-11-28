# Eleven gates and one higher-degree direction in five-term polynomial multiplication

The kernel-checked inequality $k+b\ge15$ forces at least four products of two quadratic-or-lower operands with higher-degree output in a putative eleven-AND multiplier. Here “birth” means one such physical gate. The new finite results are a twelve-word target census, an exterior-product check for all 174,251 decomposable forms, and an exact closure for one reachable prefix. The argument connecting them to all rank-one circuits is a written proof. The rank-two case remains open. [Verification levels](CLAIMS.md) · [Budget and field lower bound](../field-code/README.md)

## From a physical circuit to its quadratic space

Let $A$ be the affine Boolean functions, $Q$ the functions of degree at most two, and $T\subset Q/A$ the nine convolution coefficients. Write $W_j=A+\langle g_1,\ldots,g_j\rangle$ and $K_j=(W_j\cap Q)/A$. A redundant AND can be deleted with its value substituted into all later wires. The established unrestricted lower bound 11 therefore gives $\dim W_j/A=j$ in an eleven-gate multiplier. If $h_j=\dim W_j/(W_j\cap Q)$, then $\dim K_j=j-h_j$. Set $e_j=\dim((K_j+T)/T)$. When the final high rank is one, $h_j$ changes from zero to one exactly once, $e_j$ changes from zero to one exactly once, and

$$
\dim(K_j\cap T)=j-h_j-e_j.
$$

The first birth leaves $K_j$ unchanged. Each later gate adds one low direction, by adding the first birth to its output when necessary. The $b-1$ differences of later births from the first are independent modulo $A$, by physical nonredundancy. Their span contains at least $b-2$ independent target directions. Once $e_j=1$, every further increment of $K_j$ gives a new target modulo the previous state. These statements concern actual available operands in chronological order.

On any affine hyperplane with normal $l$, the kernel of restriction on quadratic parts consists of products $lL$, as one sees in coordinates with first variable $l$. The only nonzero decomposable targets are the three rational evaluation products. Their two-dimensional factor spaces intersect pairwise in zero. Hence at most one target direction becomes affine on a fixed hyperplane. The kernel on the ten-dimensional final $K$ has dimension at most two. At most three births can restrict to the same function modulo affine on that hyperplane, since their differences are independent.

## Four pairwise uniform partitions

For a birth $g_i=P_iQ_i$ record the four cells of the ordered Boolean pair $(P_i,Q_i)$. For births $i<j$ each symmetric difference of a cell of $i$ and a cell of $j$ is a quadratic return. It differs from $g_i+g_j$ by an affine combination of the four operands and a constant, all available to the flat simulation before gate $j$. Relative to the first anchor $g_1^*$, the additional offset $g_i+g_1^*$ is already simulated. Thus *any* earlier birth may be used to price this one without changing the anchor used for feedback.

The sixteen symmetric differences have total weight $6N$ for $N=1024$, by counting at each point. If one has weight below $3N/8$, the existing strict weight theorem builds it with at most one affine product. Otherwise all sixteen have weight $3N/8$. If $z_{uv}$ are the joint counts of the two four-valued partitions with row and column sums $r_u,c_v$, then $r_u+c_v-2z_{uv}\ge3N/8$ for all $u,v$ forces $z_{uv}=N/16$. This implication is kernel-checked. [FourCells.lean](FourCells.lean) · [Weight theorem](../rank-one-budget/WeightBudget.lean)

Call a later birth expensive in this accounting if every previous birth gives sixteen differences of weight $3N/8$. Before the first birth the flat simulation costs at most one per gate. The first birth is retained symbolically at zero cost. Every subsequent gate costs at most one except an expensive birth, which costs at most two. The low-output and high-feedback cases are the existing step theorem. The flat cost is at most $k-1+s$ for $s$ expensive births. Since the flat lower bound is 13, $k=11$ requires $s\ge3$. The first birth and any three expensive births therefore give four partitions with pairwise joint cell sizes all 64. This conclusion does not require joint independence of all four partitions. [Chronological simulation](../rank-one-budget/RankOneBudget.lean) · [Flat lower bound](../field-code/FieldEnd.lean)

For those four births every one of the sixteen corrected differences of each pair has weight 384 and polar rank four. Indeed a quadratic with polar rank $r$ has signed bias zero or absolute bias $2^{-r/2}$: square its normalized character sum, average by the displacement, and only displacements in the radical survive; on the radical the remaining sign is a character. Here the bias is $1/4$. Modulo affine, the corrected differences fill the coset

$$
  g_i+g_j+V_i+V_j,\qquad V_i=\langle [P_i]_2,[Q_i]_2\rangle ,
$$

where the brackets denote degree-two parts and the plane notation denotes the span of both actual operands. The sixteen choices independently toggle the four operands.

## The quartic case

Choose any one selected birth as origin. Every selected difference is quadratic, hence lies modulo affine in $E=K_{11}=T+\langle d\rangle$. Color the four births by the resulting two cosets of $T$. A same-color edge has $g_i+g_j\in T$ modulo affine. A cross-color edge also has a correction in $T$ if its factor span $V_i+V_j$ contains a vector outside $T$.

In the nine-bit output basis, the rank-four targets are exactly the twelve words listed in the checker. All 66 sums of two distinct words are different. Therefore this set contains no affine plane of dimension two. Whenever the edge coset meets $T$, its direction intersected with $T$ has dimension at most one, and $\dim(V_i+V_j)\le2$. Even without the following quartic assumption, all four births cannot have the same color: four affinely independent target vertices would require a tetrahedron with all edges of rank four; the checker exhausts those possibilities. The only monochromatic triangle directions are the planes with nonzero words $(219,365,438)$ and $(255,257,510)$.

If the common higher part contains a quartic term, each $V_i$ has dimension two. Dependent quadratic parts leave an affine factor after replacing $PQ$ by $P(1+P+Q)$ in the equal-parts case. Select a same-color pair. By the preceding dimension bound its two planes coincide in a plane $V$ meeting $T$ in a line $\{0,t\}$. In particular $V$ contains a vector outside $T$. Pairing either member with either remaining birth now gives the same dimension bound, regardless of color. All four planes are $V$. Every edge coset meets $T$ in a pair of rank-four words differing by $t$. The census gives at most one such unordered pair. Every edge thus has the same class modulo $V$; the sum on a triangle is zero, so that class is zero. The intersection would then be $\{0,t\}$, contradicting rank four. **This excludes a common quartic part for any quadratic defect.**

## The cubic case

**Dependent operand parts at the first birth.** Write that birth as $Pt$ with $P$ available quadratic and $t$ affine. When the two nonzero quadratic parts coincide, the Boolean identity $PQ=P(1+P+Q)$ gives this representation. The hyperplane $t=1$ is proper, since the birth is high. On that hyperplane some affine character has nonzero correlation with $(-1)^P$, because the characters are a basis. Choose its sign to give positive correlation and extend the affine form to the cube as $a$. The high representative $H'=(P+a)t$ has weight strictly below $N/4$. The first birth equals $H'+at$. Pay one affine product for $at$ and use $H'$ as symbolic anchor. Its factors $P+a,t$ are available in the flat prefix. For every later low-by-low birth, the average distance of its four cells to the single support of $H'$ is $N/4+|H'|/2<3N/8$; the resulting low corrections are available up to one flat product. For all other steps the feedback and low-output estimates use only the two available anchor factors and its nonquadratic value. Thus the common flat circuit costs at most $k$. This excludes dependent quadratic parts at the first birth here, for every defect.

**Independent operand parts at the first birth, outside the effective classes.** Write $R$ for the span of the three rational evaluation products. The pure-quadratic prefix can be generated by decomposable forms in its own quadratic space. One direct reason is that for a quadratic product of two available quadratic wires, polarity toggles give four products differing by old wires. Their supports partition the cube, hence one has weight at most $N/4$. Its polar rank is at most two, and it generates the same increment modulo the old state. Induction gives the stated spanning property. For a non-effective populated defect, all its decomposable representatives differ from one representative $d$ by elements of $R$, by the definition of effectiveness. The decomposable targets themselves lie in $R$. Thus the prefix is contained in $R+\langle d\rangle$, with $d$ decomposable. If no defect appears in the prefix, or the final defect has no decomposable representative, the prefix is contained in $R$.

Use the six independent rational evaluation covectors as the first six coordinates, in three pairs. Independent $u,v\in R$ always have $u\wedge v\ne0$. For $u,v\in R+\langle d\rangle$, an independent pair outside this first case has a basis $s,d+r$ with $0\ne s\in R,r\in R$. The Boolean fourth-degree part of the product is exactly the exterior product of the degree-two parts; repeated variables have lower degree. The finite checker enumerates every decomposable $d$ as a two-row reduced echelon basis. Of 174,251 choices, 4,584 restrict into the image of $R$ upon setting both covectors of one rational site to zero. For the remaining 169,667, $s\wedge(d+r)\ne0$ for every $s,r$ above. The zero-wedge cubic case therefore forces a rational slice on which the nonzero quadratic defect maps into the restricted target. This slice is ordinary Mul₄: two inputs vanishing at 0 or 1 share the corresponding linear polynomial factor, and vanishing at infinity drops their top coefficients. The target dimension drops from nine to seven. Losing the defect as well permits at least three physical gates to be removed. The built Mul₄ lower bound of nine then requires at least twelve gates. The $d\in R$ case was already covered by the pure $R$ calculation. [Finite checker](verify_prefix.py)

Together with the earlier effective-class reduction, these arguments exclude the eleven-gate rank-one case **at the level of a written circuit reduction supported by L and C components**. The non-effective result uses the rational Mul₄ restrictions and its verified general lower bound. Combining with the effective result additionally uses the existing written reduction for the exceptional effective class. Neither the high-rank-two case nor a general lower bound of twelve follows. [Fixed upstream Mul₄ source](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe)

## A five-gate prefix that cannot be extended

Let $z=A(0), x=z+A(1), y=z+A(\infty)$ and denote the three evaluations of $B$ by $B_0,B_1,B_\infty$. Use gates

$$
 d=xy,\quad h=zd,\quad z(d+B_0),\quad (z+x)(d+B_1),\quad(z+y)(d+B_\infty).
$$

All four last gates share their cubic part. Their three differences from $h$ recover the three rational targets, up to $d$. The defect $d+T$ has just one decomposable representative. The birth partitions already fail uniformity: the first pair has cell sizes 128,384,128,384.

The verifier forms the current space $W$ of dimension 16 and the only possible final space $S=A+T+\langle d,h\rangle$ of dimension 22. For each of the 32,768 left operands modulo constants it computes the image of right multiplication on $W$, reduces it modulo $W$, and intersects it with $S/W$. All images have zero intersection. Adding one to the left operand changes its product by an old right operand. Hence the result covers all pairs, including those using $h$. Redundant steps preserve $W$, so induction rules out any extension within this $S$. This is a reachable example satisfying the raw birth count; the stronger uniformity test rejects it.

## Reproduce and scope

With Python 3.10+ and the pinned Lean toolchain, run `./research/mul5/four-births/verify.sh`. The finite-only profile takes about three seconds. The code uses the standard libraries. The companion packages verify the prior cost bound and flat lower bound. This AI-assisted work has not received human peer review. No DOI has been assigned to this draft.
