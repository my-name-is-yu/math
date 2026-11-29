# A lower bound for a rank-$k$ matrix times two $W$'s

All tensor ranks below are exact, over $\mathbb C$, with the original modes separate. We prove $R(I_k\otimes W\otimes W)\ge 7k+1$. Let $I_k\in A\otimes B$, where $A=B=\mathbb C^k$. Write the modes of the two copies of $W$ as $C,D,E$ and $F,G,H$, with distinguished vector $e_0$ in each.

## Matrix pencil

The three-mode tensor with slices $I_{2m},N$, where $N^2=0$ and $\operatorname{rank}N=m$, has rank $3m$. This is the pencil in Chen–Friedland's Theorem 5. Here is a linear-algebra proof of its lower bound.

Suppose the pencil has $s$ nonzero terms with coefficient pairs $(u_j,v_j)$. Replace its first slice by $I+tN$, choosing $t\in\mathbb C$ so all $u_j+t v_j\ne0$. Then left multiplication of both slices by $(I+tN)^{-1}$ restores $(I,N)$. Absorbing the nonzero first-slice coefficients yields $XY=I$, $X\Delta Y=N$, with $X$ of size $2m\times s$, $Y$ of size $s\times 2m$, and $\Delta$ diagonal. On $\mathbb C^s=\operatorname{im}Y\oplus K$, with $K=\ker X$, let $P=YX$. The operator $P\Delta|_{\operatorname{im}Y}$ is conjugate to $N$. Let $Z$ be its image. Then $\dim Z=m$ and $\Delta Z\subseteq K\cap\operatorname{im}\Delta$ because $N^2=0$. With $\pi_0$ the projection onto $\ker\Delta$ along $\operatorname{im}\Delta$, we also have $Z\cap\ker\Delta\subseteq\pi_0(K)$. Indeed, if $z=P\Delta w\in\ker\Delta$, then $z-\Delta w\in K$ and $\pi_0(z-\Delta w)=z$. Rank-nullity on $\Delta|_Z$ and on $\pi_0|_K$ gives

$$
m=\dim\Delta Z+\dim(Z\cap\ker\Delta)
\le\dim(K\cap\operatorname{im}\Delta)+\dim\pi_0(K)=s-2m.
$$

The upper bound follows from the three terms of $W$ for each $2\times2$ block. The two slices of $W$ are $e_0e_1^t+e_1e_0^t$ and $e_0e_0^t$. Grouping one mode of $W$ with each mode of $I_m$ gives this pencil up to invertible changes of basis.

## Comparing the two contractions

Take an $r$-term decomposition of $I_k\otimes W\otimes W$ with nonzero terms. A term is active in a $W$ block if at least one factor in that block is outside $\mathbb C e_0$. Some term is active in both blocks. To see this, project each triple to its quotient by $\mathbb C e_0^{\otimes3}$. The target has nonzero image and every term inactive in either block has zero image.

Fix a term active in both blocks and permute within each triple so its $C$ and $F$ factors are outside $\mathbb C e_0$. Let $\phi$ and $\psi$ kill its $C$ and $F$ factors, respectively. Both contracted $W$'s are invertible matrices by the determinant in [CONTRACTIONS.md](CONTRACTIONS.md). Let $K_C,K_F\subseteq[r]$ be the indices killed by $\phi,\psi$. Let $J_C=[r]\setminus K_C$ and $J_F=[r]\setminus K_F$.

For an index $j$ let $p_j$ be the product of its factors in $B,E,G,H$, and put $d(S)=\dim\langle p_j:j\in S\rangle$. We use two span facts.

1. If a matrix has column space in the span of $d$ decomposable vectors on its column side, choose a basis of that span out of those products. Expanding every column in the chosen basis gives a decomposition of length at most $d$ in the grouping consisting of the entire row side and the individual column-side factors.
2. If a matrix is $\sum_{j\in S}\gamma_j p_jq_j^t$ with every $\gamma_j\ne0$, then its rank is at least $\dim\langle p_j\rangle+\dim\langle q_j\rangle-|S|$. Factor the matrix through $\mathbb C^{|S|}$ and bound the loss of dimension by the kernel of the left map.

**Contract $C$.** The result is $I_k\otimes M_{DE}\otimes W_{FGH}$ with $M$ invertible. Use the three groups $(A,D,F),(B,E,G),H$. This is the pencil above with $m=2k$, since $I_k\otimes M_{DE}$ flattens to an invertible $2k\times2k$ matrix across $AD\mid BE$. Its rank is $6k$. The column space of the flattening with column side $B,E,G,H$ is contained in the span of the $p_j$ over $J_C$. The first span fact gives a decomposition with $d(J_C)$ terms in the grouping $(A,D,F),(B,E,G),H$, so $d(J_C)\ge6k$.

**Contract $F$.** Use the matrix flattening with column side $B,E,G,H$ and row side $A,C,D$. For $I_k\otimes W_{CDE}\otimes M'_{GH}$, it has rank $2k$: the factors $I_k,W,M'$ contribute $k,2,1$ across this cut. Its row space is $A\otimes\langle e_0\otimes e_0,e_0\otimes e_1+e_1\otimes e_0\rangle_{CD}$. Let $q_j$ be the product of the factors in $A,C,D$ for $j\in J_F$. Their span must have dimension at least $3k$. In fact, the same row space occurs for $I_k\otimes W_{CDE}$ with row side $A,C,D$ and column side $B,E$, because $M'_{GH}$ is a nonzero vector on the other side. Applying the first span fact with rows and columns exchanged would express $I_k\otimes W_{CDE}$ with $\dim\langle q_j\rangle$ terms in the grouping $(B,E),(A,C),D$, which is the pencil with $m=k$. By the second span fact,

$$
d(J_F)\le |J_F|-k.
$$

Since each additional $p_j$ increases span dimension by at most one,

$$
6k\le d(J_C)\le d(J_C\cup J_F)\le d(J_F)+|J_C\setminus J_F|
   \le r-|K_C\cap K_F|-k.
$$

The intersection contains the chosen pivot. Hence $r\ge 7k+1$. The comparison also gives $r\ge 7k+|K_C\cap K_F|$ for any two such contractions with a common killed term. We can reverse the roles of the two triples or exchange $A,B$.

## Equality constraints for $k=2,r=15$

For any term active in both triples and any choice of a non-$e_0$ factor in each, the two killed direction classes intersect at that term alone. All the dimension inequalities above are equalities.

- $d(J_C)=d(J_C\cup J_F)=12$ and $d(J_F)=|J_F|-2$. In particular the products in $B,E,G,H$ excluding the pivot span exactly 12 dimensions.
- The span of the products in $A,C,D$ over $J_F$ is a six-dimensional space containing $A\otimes\langle e_{00},e_{01}+e_{10}\rangle$.
- The vectors indexed by $J_C\setminus J_F$ add one dimension each to the span over $J_F$. Every $p_j$ over $J_F\setminus J_C$ lies in the span over $J_C$.
- An invertible $W$-contraction kills at most three terms. The resulting seven-mode tensor has rank 12 by the pencil lower bound and the product upper bound.

## Other tensor families

Suppose $S$ is any nonzero tensor on its own modes with bipartition flattening rank $k$. Then $R(S\otimes W\otimes W)\ge7k+1$. Group the modes of $S$ on each side of the cut and map those two spaces to the rank-$k$ matrix support. This yields $I_k$ up to invertible transformations. Each original pure term maps to a pure term in the new grouping or to zero.

For $d,e\ge3$ we get the stronger family bound

$$
R(S\otimes W_d\otimes W_e)\ge7k+d+e-5.
$$

Here $W_d$ has one $e_1$ among $d$ factors. In any chosen mode of $W_d$, some term has nonzero $e_1$-coordinate, since contraction by $e_1^*$ is nonzero on the target. Kill that term by $(a,b)=(v_1,-v_0)$. The resulting $W$-factor is $aW_{d-1}+be_0^{\otimes(d-1)}$ with $a\ne0$. This is equivalent to $W_{d-1}$: apply the shear $e_1\mapsto e_1+(b/a)e_0$ in one surviving mode and multiply by $a$. Hence reducing a block by one mode costs at least one term. Iterating gives the displayed bound from the two triples.

The $7k+1$ bound also applies when either triple is replaced by any tensor restricting to $W$ under grouping and local linear maps. For example, taking $S$ to be a product of $l$ two-mode identity matrices gives the bound $7\cdot2^l+1$ on an order-$2l+6$ family. Taking $S$ to be a GHZ tensor with local dimension $k$ gives the bound $7k+1$ at every order of $S$ at least two.

## Literature

Chen–Friedland's Theorem 5 computes the pencil rank, and Proposition 9 and Theorem 10 use independence and dependence after two contractions for the unstabilized case $k=1$. Open Problem 16(3) asks whether the case $k=2$ has rank 16. The quantitative comparison above uses both span dimensions and the rank inequality for a product of matrices. [Chen–Friedland, arXiv:1708.08578v2](https://arxiv.org/pdf/1708.08578)

Canino–Casarotti–Santarsiero's Theorem 1.1 supplies upper bounds for the tensors $W_{d_1}\otimes\cdots\otimes W_{d_l}$, and Theorem 4.5 determines their partially symmetric border rank. Section 4.1 discusses improving decompositions from unions of rational normal curves. [Canino–Casarotti–Santarsiero, arXiv:2512.05828v1](https://arxiv.org/html/2512.05828v1)

Bruzda–Friedland–Życzkowski Section 6.4 gives the published interval for the nine-mode cubic product and reviews the unstabilized proof. No statement of the rank-two-stabilized lower bound was located in the cited comparisons. [Bruzda–Friedland–Życzkowski, arXiv:1912.06854](https://arxiv.org/abs/1912.06854)
