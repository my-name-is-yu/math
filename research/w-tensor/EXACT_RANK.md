# Ordinary ranks of disjoint products of W tensors

Let $W_d=\sum_{a=1}^d e_0^{\otimes(a-1)}\otimes e_1\otimes e_0^{\otimes(d-a)}$. Over $\mathbb C$, for integers $k\ge1$, $m\ge1$ and $d_i\ge2$, we prove

$$
R\left(I_k\otimes\bigotimes_{i=1}^m W_{d_i}\right)
=k\,2^{m-1}\left(2+\sum_{i=1}^m(d_i-2)\right).
$$

All $2+\sum_i d_i$ modes are separate. For $k=1$, the two one-dimensional identity modes can be omitted. In particular $R(I_2\otimes W_3\otimes W_3)=16$ and $R(W_3^{\otimes3})=20$. Chen–Friedland's Lemma 15 also gives $R(W_3^{\otimes3})\ge17$ from the first equality. Chen–Friedland also record rank 16 for the three-mode Kronecker cube. [Chen–Friedland, Lemma 15 and Open Problem 16(3)](https://arxiv.org/pdf/1708.08578#page=9)

The cubic cases have Lean-checked lower bounds over every field and exact ranks over characteristic zero. The general varying-degree formula below has a written proof. [Claim register](CLAIMS.md)

## Multilinear moments of an arbitrary decomposition

Take any finite decomposition, discard its zero summands, and let $r$ be the number of remaining terms. A lower bound for $r$ also bounds the original length. Every remaining local factor is nonzero. Write the vectors in the identity modes as $u_\nu,v_\nu\in\mathbb C^k$. In each individual binary mode, use a shear sending $e_0\mapsto e_0$, $e_1\mapsto e_1+\gamma e_0$. Choose $\gamma$ in that mode so that every transformed factor has nonzero $e_0$ coefficient. There are finitely many forbidden values. Absorb these coefficients into a scalar $w_\nu$ for each term. Its remaining normalized factors then have the form $e_0+\xi_{\nu,a}e_1$, one coordinate $\xi_{\nu,a}$ for each binary mode $a$. The transformed $W_{d_i}$ is $W_{d_i}+g_i e_0^{\otimes d_i}$, where $g_i$ is the sum of the shears in that block.

Use different variables for the modes of block $i$: $x_i,y_i$ and $z_{i,a}$ for $1\le a\le d_i-2$. Write $\xi_\nu$ for the full coordinate tuple of term $\nu$. For any function defined at those tuples put

$$
\mathcal L(P)=\sum_{\nu=1}^r w_\nu u_\nu v_\nu^{\mathsf T}\,P(\xi_\nu).
$$

Let $\ell_i$ be the scalar functional on polynomials of degree at most one in *each* of the variables of block $i$. Its values are $g_i$ on $1$, $1$ on every individual variable, and $0$ on every square-free monomial of degree at least two. Comparing tensor coefficients gives, whenever each $P_i$ has degree at most one in each of its own variables,

$$
\mathcal L\left(\prod_i P_i\right)=I_k\prod_i\ell_i(P_i).
\tag{1}
$$

No equalities between the coordinates of different modes are assumed. Equation (1) is the only moment information used below.

## Left and right tests in one block

Suppress $i$, write $h_a=1+t_a z_a$, and put $H=\prod_a h_a$. Take the $t_a$ as independent indeterminates. All matrix calculations take place over their rational function field, so every $h_a$ at every node is invertible. Use basic left tests $(1,x)$ and basic right tests $(1,y)$. For each $a$ use one additional left test $f_a=x-z_a/h_a$ and one additional right test $g_a=y-z_a/h_a$.

For two basic tests, the matrix of $\ell(H\cdot\text{left}\cdot\text{right})$ is

$$
B=\begin{pmatrix}g+\sum_a t_a&1\\1&0\end{pmatrix},
\qquad\det B=-1.
\tag{2}
$$

Here $g$ denotes the constant moment of this block. The following identities determine the other pairings.

- Pairing $f_a$ with a basic right test $y^b$ for $b\in\{0,1\}$ gives $Hxy^b-(H/h_a)z_a y^b$. This is multilinear. For $b=0$ the two linear moments cancel, and for $b=1$ both terms have degree at least two. Pairing a basic left test with $g_a$ works by exchanging $x,y$.
- For distinct $a,b$, the polynomial $H f_a g_b$ expands to $Hxy-(H/h_b)xz_b-(H/h_a)yz_a+(H/(h_a h_b))z_a z_b$. Every monomial is square-free and has degree at least two. Thus its moment vanishes.
- For the same index $a$, the expansion is
  $$
  H f_a g_a=Hxy-(H/h_a)(xz_a+yz_a)+(H/h_a)\frac{z_a^2}{h_a}.
  \tag{3}
  $$
  The first terms have zero moments. At each fixed point of the decomposition, $t_a z_a^2/(1+t_a z_a)$ has limit $z_a$ as $t_a\to\infty$, including at $z_a=0$ where the expression is identically zero. This is an exact identity of constant terms after substituting $u=1/t_a$: $z_a^2/(u+z_a)$ is regular at $u=0$ for nonzero $z_a$ and equals $z_a$ there.

## The matrix on all the modes

Take a list of left tests on all blocks, and a corresponding list of right tests. In the first family take all products of basic tests. For each pair $(i,a)$, add a family that uses the single additional test $f_{i,a}$ on the left and $g_{i,a}$ on the right in block $i$, and all products of basic tests on the other blocks. The common length of the two lists is

$$
N=2^m+\sum_i(d_i-2)2^{m-1}.
$$

For a left test $P$, a right test $Q$, and $H_{\rm all}=\prod_i H_i$, set the $k\times k$ entry of a block matrix $G$ to $\mathcal L(H_{\rm all}P Q)$. This is a $kN\times kN$ matrix. Its sum over nodes has at most $r$ rank-one matrix terms: in term $\nu$ the left vector is $(P(\xi_\nu))_P\otimes u_\nu$, the right vector is $(Q(\xi_\nu))_Q\otimes v_\nu$, and the scalar is $w_\nu H_{\rm all}(\xi_\nu)$. Thus $\operatorname{rank}(G)\le r$ over the rational function field, by the rank-one matrix factorization.

Order rows and columns by the test families. Distinct families have zero mutual blocks by (1) and the basic–additional or distinct-additional cancellation above. In each case every factor to which (1) is applied is multilinear. The basic diagonal block is invertible by (2): it is $(\bigotimes_i B_i)\otimes I_k$, with rows and columns in the stated product order.

For the diagonal block indexed by $(i,a)$, equation (3) leaves only the rational term. Multiply this block by $t_{i,a}$, make the substitution $u=1/t_{i,a}$ and specialize to $u=0$. Entrywise this replaces $t_{i,a}z_{i,a}^2/h_{i,a}$ by $z_{i,a}$, by the regularity at each fixed node proved above. In block $i$ the resulting local moment is $\ell_i(z_{i,a}\prod_{b\ne a}h_{i,b})=1$. Elsewhere the moments form $B_j$. Equation (1) therefore gives $(\bigotimes_{j\ne i} B_j)\otimes I_k$ at the specialization. This matrix is invertible, so the original diagonal block has nonzero determinant in the rational function field.

Every diagonal block is thus invertible in the same field. Hence $G$ has rank $kN$, giving $r\ge kN$. The construction of $G$ uses the nodes of a finite exact decomposition; the argument bounds ordinary rank.

## Matching upper bound

For $m\ge2$ and all $d_i\ge3$, the upper bound for the $W$ blocks is the construction of Canino–Casarotti–Santarsiero, and $I_k$ contributes $k$ terms. Here is a finite-character certificate that also covers all $d_i=2$ cases. It is the $b_i=1$ specialization of the character construction in Zhu–Nie, Proposition 8.2. [Canino–Casarotti–Santarsiero, Theorem 1.1](https://arxiv.org/abs/2512.05828) · [Zhu–Nie, Proposition 8.2](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

Write $\delta_i=d_i-2$, $D=2+\sum_i\delta_i$, and $\zeta$ for a primitive $2D$-th root of unity. For signs $\varepsilon\in\{\pm1\}^m$ with $\varepsilon_1=1$, choose $p\in\{0,1\}$ by $(-1)^p=\prod_i\varepsilon_i^{\delta_i}$. For $0\le j<D$ set $\theta_i=\varepsilon_i\zeta^{p+2j}$. Use the $N=2^{m-1}D$ pure tensors

$$
\frac{\prod_i\theta_i^{-(d_i-1)}}{N}
\bigotimes_i (e_1+\theta_i e_0)^{\otimes d_i}.
\tag{4}
$$

For a coordinate containing $c_i$ copies of $e_0$ in block $i$, put $\lambda_i=c_i-(d_i-1)$ and $s=\sum_i\lambda_i$. The sum over $j$ is zero unless $D$ divides $s$. If $s=D\sigma$, the sum over signs vanishes unless $\lambda_i-\delta_i\sigma$ is even for every $i\ge2$, which then holds for $i=1$ by the sum. In the latter case $\mu_i=(\lambda_i-\delta_i\sigma)/2\in\mathbb Z$ and $\sum_i\mu_i=\sigma$. For $\sigma>0$, the inequalities $\lambda_i\le1$ force every $\mu_i\le0$, which contradicts the sum. For $\sigma<0$, the inequalities $\lambda_i\ge-\delta_i-1$ force every $\mu_i\ge0$, again a contradiction. When $\sigma=0$, every $\mu_i\le0$ and their sum is zero, giving $\lambda_i=0$ for all $i$. Thus (4) has coefficient 1 exactly on the target coordinates. Tensoring with the $k$ standard terms of $I_k$ gives $kN$ terms.

## Scope and checks

Zhu–Nie's November 2026 manuscript uses a weighted Gram matrix for the **partially symmetric** rank of products of binary monomials. Here independent left and right tests, based on different modes $x_i$ and $y_i$, make every known polynomial moment multilinear in the original variables. The proof also uses the rank-one matrix weight $u_\nu v_\nu^{\mathsf T}$ directly. These are the two changes that allow the lower bound for the separate-mode tensor with an identity factor. [Zhu–Nie, Theorem 1.1 and Sections 5–7](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

The small cases are $R(W_3)=3$, $R(I_2\otimes W_3)=6$, and $R(I_2\otimes I_2\otimes W_3)=12$. For the last case, grouping the two left identity legs and the two right identity legs gives $I_4$ for the lower bound. The upper bound uses the four terms of the two identities on separate modes. These agree with the pencil computation in [LOWER_BOUND.md](LOWER_BOUND.md). The general proof also gives $R(S\otimes\bigotimes_i W_{d_i})\ge kN$ whenever a bipartition flattening of a separate tensor $S$ has matrix rank $k$. Apply the bound after grouping that bipartition.

With mode dimensions unchanged, the border rank of each tensor in the theorem is $k\,2^m$. An upper bound follows from the difference quotient of two pure powers for each $W_d$. A bipartition splitting the two identity legs and splitting each $W_d$ into two nonempty sets has matrix rank $k\,2^m$. In particular the border ranks of both $U$ and $W_3^{\otimes3}$ are eight.


The lower-bound proof uses only scalar extension, rational identities and the invertibility of (2). It works over any field: for a finite ground field, extend to an infinite field before selecting the shears. Any decomposition over the smaller field remains a decomposition over the extension. The upper bound (4) uses complex roots of unity, so equality over a specific finite field needs a construction over that field. The rational nonsymmetric pair certificate reduces modulo $3$ and $5$, and Chen–Friedland's rational cubic certificate in this repository reduces modulo $5$. These give $R_{\mathbb F_3}(U)=R_{\mathbb F_5}(U)=16$ and $R_{\mathbb F_5}(W_3^{\otimes3})=20$. The lower bounds exclude lengths 15 and 19 over all three fields $\mathbb F_2,\mathbb F_3,\mathbb F_5$ without a finite-field search.
