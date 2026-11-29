# Flattening with a bounded number of higher-degree directions

Write $A$ for the affine Boolean functions and $D$ for the functions of degree at most two. A history with $s$ ANDs has higher rank $\rho$ if the images of its gates span a space of dimension $\rho$ modulo $D$. All bounds below simultaneously cover every quadratic readout of the given history. The deductions in this file are level P.

## An additive bound for higher rank one

For every nonzero higher-rank-one history,

$$
     Q\ \le\ s+8.
$$

Here $b$ counts the ANDs with two quadratic-or-lower operands and higher-degree output. The existing [kernel theorem](../rank-one-budget/CLAIMS.md) gives $Q\le s+b-2$. The bound above is independent of $b$, the input count and the output dimension. The constant eight is an upper bound. The known six-gate example gives a lower bound of one on the best such constant.

### Flattening when all high representatives use a common set of coordinates

Suppose there are $d$ independent *linear* coordinates $w$ such that every gate has a representative of its class modulo $D$ which is a function of $w$ alone. Choose a linear section of the high span by taking one such representative for each basis direction. For each wire write $g=H_g(w)+z_g(w,y)$ with $z_g\in D$, where $y$ completes the input coordinates. Then $Q\le\binom d2+s$. If the actual chronological pivot gates depend only on $w$, choose each of them as its own representative. Their low corrections are zero and the stronger bound is

$$
     Q\ \le\ \binom d2+s-\rho.
$$

**Local form.** Let $p,q,z$ be quadratic or lower and let $A_0,B_0,C_0$ be any functions of $w$. If $z+C_0=(p+A_0)(q+B_0)$, then $z$ is an XOR of at most one affine product, an affine function, a quadratic on $w$, and a selection of $p,q$. This statement also applies when some of the functions of $w$ coincide or are themselves quadratic.

Precompute all $w_iw_j$ for $i<j$. This makes all quadratic functions of $w$ available. For each ordinary AND take its four disjoint fiber indicators $F_j$, one per two-bit operand value. Thus $F_j=H_j(w)+z_j(w,y)$. The four $z_j$ differ from the desired correction by the two low operands and constants, all available by induction. For any fixed exterior input $t$,

$$
     F_j(w,y)+F_j(w,t)=z_j(w,y)+z_j(w,t).
$$

The last term is available in the precomputed bank. Write $p_j(w)=\Pr_y[F_j(w,y)=1]$. Averaging the weight of the left side over a uniform independent $t$ and the four choices of $j$ gives

$$
 \tfrac14\sum_j 2\mathbb E_w[p_j(w)(1-p_j(w))]
 =\tfrac12(1-\mathbb E_w\textstyle\sum_j p_j(w)^2)\ \le\ 3/8.
$$

Equality requires all four probabilities to equal $1/4$ at *every* $w$. In that event, for each $j$, the conditional sign bias of the quadratic $z_j$ as a function of $y$ is $(-1)^{H_j(w)}/2$. Whenever the conditional bias of a quadratic is nowhere zero, its sign is a quadratic character of $w$. Indeed, put the quadratic part in $y$ into symplectic form by a single linear change of $y$, independent of $w$. The coefficient of every radical coordinate must vanish identically, or the bias would vanish at some $w$. Each symplectic pair with part $uv+a(w)u+b(w)v$ contributes $(-1)^{a(w)b(w)}/2$, where $a,b$ are affine. Multiplication with the sign of the residual quadratic in $w$ proves the assertion. Hence in the equality case all $H_j$ have zero high class. The functions of $w$ added to the operands are then also quadratic, by taking differences of fiber indicators and subtracting their known low parts. All these quadratic corrections on $w$ are precomputed. The usual four-fiber flattening lemma applies to the quadratic gate and its two quadratic operands, using at most one new affine product. In every other case some quadratic difference has weight strictly below $3/8$, and costs at most one affine product. This proves the simulation by induction. With actual pivots depending only on $w$, take each pivot itself as its representative and pay zero at its birth.

### Why a bounded coordinate set suffices at rank one

Let the actual first high gate be $H=UV$ with both factors quadratic or lower. Start the [rank-one chronological simulation](../rank-one-budget/README.md) with this gate as anchor. A step using the high class as an operand costs at most one. A new AND with low operands and low output also costs at most one. At a repeated low-by-low birth $K=PQ$, consider the sixteen quadratic differences between the four cells for $(U,V)$ and the four cells for $(P,Q)$. Each difference gives $H+K$ up to old low wires. On each input, exactly six of the sixteen differences take the value one. If one difference has weight less than $3/8$, the step costs at most one. If this always works, the total cost is at most $s-1$.

At the first repeat where it fails, every one of the sixteen differences has weight exactly $3/8$. By the quadratic weight spectrum every such difference has polar rank four. Fix one cell of $(P,Q)$ and vary only the cell of $(U,V)$. The four resulting functions $f_i$ have XOR one. Each has positive sign bias $1/4$, so in symplectic normal form it equals a sum of two products of four affine forms. Indeed the radical linear part must vanish by nonzero bias. Completing the two symplectic pairs leaves a constant of zero by positive bias.

Collecting the sixteen affine forms defines an affine map into sixteen coordinates. Its image lies in the value-one locus of the standard hyperbolic quadratic $q_0=\sum_{i=1}^{8}a_i b_i$, since $\sum_i f_i=1$. Every affine subspace of that locus has dimension at most seven. Its direction $L$ is totally isotropic for the nondegenerate symplectic polar form, hence has dimension at most eight. In dimension eight, $L^\perp=L$. On the translates of an affine constant slice, the linear part of the restricted quadratic is the polar pairing with the translating vector. Every other parallel slice therefore has zero sign bias, and the slice with value one would force a negative global bias. But $q_0$ has positive global bias $2^{-8}$. This rules out dimension eight.

All four $f_i$ thus depend on at most seven common linear coordinates. The union of the two birth cells with either given operand bit equal to one recovers that operand; XORing the corresponding two $f_i$ cancels the fixed second cell. Therefore $U,V$, and hence the actual anchor $H=UV$, depend on those same seven coordinates. Restarting the simulation with the preceding theorem gives $s-1+\binom72=s+20$.

### Sharing the coordinate bank across all births

It remains to treat histories for which the flat cost of all quadratic readouts actually exceeds $s$. By the [coset minimum and common support lemma](SEVEN-GATE-LOCALIZATION.md), all four cells of *every* birth depend on the same space $W$ of at most seven linear coordinates. Briefly, a representative of the high coset of weight below $1/4$ would let one simulate even the first birth for one product by the four corrected cells. Thus every birth cell minimizes weight in that coset. If the coset has a representative on $W$, a minimum word is independent of every exterior variable: replacing such a variable by arbitrary affine functions of the others and comparing the complementary choices forces the corresponding affine derivative to vanish. The preceding paragraph supplies the initial support $W$. As a consequence, every gate with two low operands and high output is literally a function on $W$.

The two quadratic symbols of the first birth operands are independent. In the dependent case shear the two factors so that one, $L$, is affine, correcting by a low wire if necessary (use $uv=u(1+u+v)$ when the symbols coincide). For the other factor $P$, some affine function $a$ gives $P+a$ weight strictly below $1/2$, by Fourier completeness and a choice of sign. Both $(P+a)L$ and $(P+a)(1+L)$ represent the same high coset, and their weights sum to less than $1/2$. One would have weight below $1/4$, contradicting separation.

Flatten the prefix before the first birth at cost at most its length. The prefix already supplies the two independent symbols just proved, both inside $\Lambda^2 W$. The pairwise products of a basis of $W$ span all its quadratic symbols. Choose from them a basis of the quotient by the two supplied symbols. At most $\binom72-2=19$ additional affine products supply every quadratic function on $W$, including affine remainders for free. Retain the first actual birth as the symbolic anchor. Every other birth differs from it by a quadratic function on $W$, so every birth costs zero in this simulation. At a gate with a high operand, the original one-product feedback theorem applies, since the anchor factors and all chronological low corrections are available. A low-by-low gate with low output also costs at most one. Hence for separated histories $Q\le s-b+19$. Together with $Q\le s+b-2$ this gives $Q-s\le\lfloor(19-2)/2\rfloor=8$. Histories with $Q\le s$ already satisfy the asserted bound.

In a separated history the first birth is at gate four or later by the [early-birth transfer proof](STRUCTURE.md). Hence $b\le s-3$ and $Q-s\le\min(8,s-5)$. For $s\le13$ the ratio is bounded by $2-5/s$, increasing to $21/13$; for $s\ge13$ it is bounded by $1+8/s$, decreasing from the same value. Together with the histories of cost $Q\le s$ this gives **$Q/s\le21/13$** for nonzero high rank one. This is an upper bound on the optimal-cost ratio when the history is a minimum general circuit.

## A bound for higher rank two and for arbitrary fixed rank

For $\rho\ge2$ one has

$$
       Q\ \le\ \rho(s-\rho)-\rho+2 .
$$

In particular $\rho=2$ gives $Q\le 2(s-2)$. This bound does not require bounded coordinate support for the two representatives. The proof uses the discreteness of the quadratic Walsh spectrum. Write $\chi_f=(-1)^f$. If a quadratic $z$ can be expressed in signs of available low wires as $\chi_z=\sum_w c_w\chi_w$, then some available $w$ satisfies

$$
    |\mathbb E\chi_{z+w}|\ge 1/\textstyle\sum_w |c_w|.
$$

Multiply by $\chi_z$ and average to see this. For a quadratic of polar rank $2t$ the absolute bias is zero or $2^{-t}$. Thus total coefficient mass at most $2^k$ guarantees at most $k$ new affine products for $z$ modulo the bank, and a strict inequality saves a further product.

Retain a symbolic pivot whenever the current gate increases the high rank. Its correction is zero. At each other gate the new correction $z$ is the XOR of the given product and a selection of the $r\le\rho$ actual earlier pivots. Every operand is an XOR of pivots and an available low wire. Each pivot itself was formed by an AND of such earlier operands. Expand backwards, starting with the new AND and then processing the $r$ pivot ANDs once each. When a phase contains the value of a gate with operands $u,v$, use

$$
      \chi_{uv}=(1+\chi_u+\chi_v-\chi_{u+v})/2 .
$$

Its four children have twice the mass of the parent. A phase missing that gate passes through with its mass unchanged. Without even collecting equal leaves, the final mass is at most $2^{r+1}$. The previous paragraph gives a cost of at most $r+1$.

A nonpivot can need the charge $\rho+1$ from this argument only if $r=\rho$ and *every* node branches four ways at every level. In such a full tree, the coefficient of pivot $i$ when its turn arrives is its original output-selection bit plus the sum of its two operand-incidence bits at each later expanded gate, multiplied by the two freely chosen branch bits at that gate. For this affine function of independent branch bits to be identically one, the original selection bit must be one and every incidence bit must be zero. Therefore all pivots and the new AND have low operands, and the new high class is the sum of all pivot classes. At the first such step charge $\rho+1$. Every subsequent step satisfying the same exceptional conditions has the very same high class. Use the first exceptional product as an alternative representative. Both it and the current product have low operands; expanding just those two products gives mass at most four, hence charge at most two. Differences from the original choice of representative are already in the bank. Every other nonpivot costs at most $\rho$. Finally the first physical AND has affine operands and costs at most one, saving $\rho-1$ in the budget of $\rho$ per nonpivot. There are $s-\rho$ nonpivots. Adding the single possible extra charge gives the displayed estimate.

### A sharper rank-two budget from the first high gate

For rank two and $s\ge5$, all quadratic readouts have a simultaneous flat circuit of cost at most $2s-5$. In particular six gates of rank two have quadratic cost at most seven. Write $k=s-2$ for the number of nonpivots. The preceding proof charges at most two per nonpivot with a possible charge of three at the first full-tree exception. The first gate costs at most one. If there is no exception, this already gives $2k-1$. If the first pivot is at gate three or later, the first two gates form a quadratic prefix flattenable for two products, saving two from the baseline. The single exception then gives at most $2k-1$.

Suppose the first pivot is gate two and an exception occurs. Both pivot gates and the exceptional gate have low operands. Write $d$ for the first affine product, choosing its two independent affine factors as coordinates so its support has measure $1/4$. The first pivot equals $(d+L)b$ up to an old low wire, for affine $L,b$: among two operands in the span of the affine functions and $d$, a change of factor basis makes one affine. Spend one product on $Lb$. Represent the high class by $H'_1=d(b+i)$ with the constant $i$ minimizing its weight. Its weight is at most $1/8$, and its difference from the actual pivot is in the paid low bank. Before the second pivot, every nonpivot now costs at most one by the four-fiber argument with this light representative. [Four-fiber simulation](STRUCTURE.md#one-higher-degree-direction)

If the second pivot is at gate four or later, at least one such nonpivot occurs before it. The extra saving there offsets the product $Lb$. At any full-tree exception $K$, use the four cells of the second pivot and the four cells of $K$. All operands are low, so the sixteen choices $H'_1+C_2+C_K$ are quadratic and differ from the required correction only by terms in the simulated low bank. At each input a uniform independent choice of the two cells gives $C_2+C_K=1$ with probability $3/8$. Hence their mean weight after adding $H'_1$ is $3/8+\Pr[H'_1=1]/4<7/16$. A quadratic below that weight has polar rank at most four and costs at most two products. For every other nonpivot retain the preceding two-product estimate using the actual physical pivots. Changing the symbolic representative only added already simulated low wires. There are now two nonpivots of cost at most one, including the initial blade, plus one paid product at the first pivot, for a total of at most $2k-1$.

Finally suppose the second pivot is gate three. Its low operands still belong to the span of the affine inputs and $d$, so both pivots have forms $(d+L_i)b_i$ modulo old low wires. Pay for both $L_i b_i$ and select $H'_i=d(b_i+c_i)$. Fix one point of the support of $d$ and choose the constants $c_1,c_2$ so both representatives vanish there. Their union of supports has measure strictly less than $1/4$. For each later AND correct its four fiber indicators by the unique combinations of these two representatives making them quadratic. Outside the union exactly one corrected indicator is one. Everywhere their XOR is one, since the four high labels sum to zero, so at most three are one inside the union. Some corrected indicator therefore has weight below $3/8$. Their pairwise differences lie in the simulated low bank, proving a one-product extension at every later gate. Paying one product at each of the two pivots gives total cost at most $s\le 2s-5$.

## Slack and five-term polynomial multiplication

For a minimal history set $s=M$ and let $m$ be the dimension of its target modulo affine functions. The [wire-space dimension bound](../CLAIMS.md) gives $\rho\le s-m$. Hence slack zero gives $Q=M$; slack at most one gives $Q\le M+8$. In particular the latter costs have $Q/M\le1+8/M$ when $M>0$. More generally a fixed slack bounds the factor independently of the number of outputs, using the rank-specific estimates above. For example slack at most two and $M\ge5$ give $Q\le\max\{M+8,2M-5,M\}$.

For $\mathrm{Mul}_5$, $Q=13$ and $m=9$. At $s=11$, the rank-two estimate permits $Q\le17$; at $s=12$ it permits $Q\le19$. The rank-one additive bound also permits 13 in both budgets. Thus these inequalities yield neither an unconditional 12 nor a 13 lower bound from this application. The unrestricted lower bound 11 remains the one established [in the repository](../CLAIMS.md). The bound at rank two is multiplicative. The rank-one proof localizes the fixed product because every potentially expensive difference lies on the boundary weight $3/8$. Two independent high directions allow a nonpivot correction involving three low-by-low products; the corresponding fiber average can reach $7/16$, which also permits polar rank six. No corresponding argument here localizes both anchors at the first step that needs more than one product. The [general additive theorem](ADDITIVE.md) instead regularizes the common pivot-operand data and then uses the local bounded-coordinate lemma. Its allowance depends only on the higher rank. The unrestricted supremum of $Q/M$ remains open.

## Finite cross-checks

Run `python3 -B research/mul5/small-budget/upper_check.py` from the repository root. For all 65,536 quadratic-or-lower functions on five variables with the first three fixed, the checker computes the four-point sums directly. In all 32,896 cases with nowhere-zero conditional bias, the sign has zero cubic coefficient. With variables $a,b,c,y,t$, it takes every pair (allowing equality) from the span of $a,b,c,y,t,ay,bt,cy,ct,yt,abc$. Of these products 9,558 have zero high class and 2,322 have class $abc$ modulo quadratic functions. Every one has a one-product correction over the two low operands and the quadratic bank on $a,b,c$, by enumerating the possible affine corrections and linear products. Finally all 256 formal three-gate templates on six separate low-operand symbols are evaluated by a Walsh transform; exactly the single exceptional template in the proof reaches normalized coefficient mass eight. These checks have level C and do not replace the all-arity proofs.
