# A. Separate-mode lower-bound audit

Audit target is the immutable contents of [PR #2 at a562a01](https://github.com/my-name-is-yu/math/blob/a562a0182731ba81b734d0968f6eef1507dfd21e/research/w-tensor/EXACT_RANK.md). The proposed result concerns an arbitrary finite decomposition of $I_k\otimes\bigotimes_i W_{d_i}$, with every original mode separate and complex scalars. The audit passes for this written lower bound. The rank bounds in B below are no longer conditional on A.

## Findings and scope

| Severity | Finding | Disposition |
|---|---|---|
| Critical, major | No verified error in the lower bound | The four checks below rederive the argument for arbitrary finite decompositions. |
| Minor citation scope | The upper-bound sentence in EXACT_RANK.md omits the condition of at least two blocks on the CCS citation | The proof's independent equation (4) covers a single block. |
| Citation clarification | The current nine-page author-hosted Zhu–Nie paper and the 16-page GitHub manuscript are distinct versions | The PR's Proposition 8.2 is correct at its pinned GitHub SHA. The nine-page paper has no Proposition 8.2. |
| Scope | Mode grouping invalidates the per-atom identification of products of local coordinates with tensor coordinates | A rank-seven decomposition gives a nonzero off-diagonal matrix entry under the invalid identification. The separate-mode proof does not make that identification on grouped input. |

The audit covers the written algebra, exact independent reproductions, and specified literature searches. At the revision examined in this note, the full written theorem had not been checked in a proof assistant. The later [statement audit](STATEMENTS.md) gives the precise scope of the current formal results. The searches establish what the examined sources state and do not establish priority across unpublished work.

## Re-derivation

1. **Charts and transformed target.** Every nonzero local factor is $a e_0+b e_1$. Under $e_1\mapsto e_1+\gamma e_0$, its first coordinate is $a+\gamma b$. If $b=0$, $a\ne0$. Otherwise one $\gamma$ is forbidden. Choose a separate shear for each original mode by finite avoidance. Each term of $W_d$ has exactly one $e_1$, so the transformed target is $W_d+(\sum_j\gamma_j)e_0^{\otimes d}$. After scaling each atom, the coordinates of its pure product on a set of slots are products of its corresponding individual affine coordinates. This yields equation (1) on square-free monomials, with its scalar functionals extended linearly to the rational function field.

2. **All uses of (1).** Within a $W$ block write $H=h_a H_a$, $H_{ab}=H/(h_a h_b)$ for distinct hinges, and $h_a=1+t_a z_a$. The basic product is $Hx^p y^q$, $p,q\in\{0,1\}$. A single extra on the left gives $Hx y^q-H_a z_a y^q$. For $q=0$ their linear moments are both 1, and for $q=1$ all monomials have degree at least two. The right-extra calculation exchanges $x,y$. Two different hinge extras give $Hxy-H_a yz_a-H_b xz_b+H_{ab}z_a z_b$. Every term has distinct variables because its $z$'s have had their own $h$'s removed. For the same hinge, the three polynomial terms $Hxy-H_a yz_a-H_a xz_a$ are square-free with zero moments. The only remaining term $H_a z_a^2/h_a$ is evaluated on the atoms directly. Across blocks the variable sets are disjoint. The basic matrix is $\left(\begin{smallmatrix}g+\sum t_a&1\\1&0\end{smallmatrix}\right)$ and its determinant is $-1$.

3. **Specialization.** Hold the other indeterminates in the coefficient field $K_0=\mathbb C(t_b:b\ne a)$. Substitute $u=1/t_a$ after scaling the diagonal block by $t_a$. At an atom with $z_a=0$ the scaled term is identically zero. At any other atom $z_a^2/(u+z_a)$ lies in $K_0[u]_{(u)}$ and specializes to $z_a$. Thus all entries and their determinant are regular at zero. The specialized block is the tensor product of the other basic matrices with $I_k$, because the local moment of $H_a z_a$ is 1. Its determinant is nonzero, so the original determinant is a nonzero rational function. Each diagonal block uses its own specialization only to show nonvanishing in the same rational function field. No joint limiting path is needed.

4. **Rank budget.** If $E$ and $F$ have columns $P(\xi_\nu)\otimes u_\nu$ and $Q(\xi_\nu)\otimes v_\nu$, respectively, then $G=E\operatorname{diag}(w_\nu H_{\rm all}(\xi_\nu))F^{\mathsf T}$. These are matrices over the same rational function field and the inner dimension is $r$. The left and right evaluations may be different. The argument needs neither positive weights nor conjugation.

## Independent arithmetic and the grouped control

The Python implementation in [audit_equations.py](audit_equations.py) was written without reading the PR's original Python. It reconstructs different rational 8-, 16- and 20-term identities, checks their coefficient arrays, splits the exact decompositions with random rational choices, and checks the blocks through both direct evaluation and symbolic local calculations. Random arbitrary tensors serve as negative controls for diagonality.

[check_grouped.py](check_grouped.py) uses a published ternary rank-seven decomposition of $W\boxtimes W$. It matches all 64 entries. In the grouped $z$-mode the normalized joint coordinate $z_{12}$ and the product of marginal coordinates $z_1z_2$ are distinct functions of an arbitrary local vector. With the displayed chart, the target prescribes $L(x_1y_1z_{12})=0$, while direct evaluation on the seven atoms gives $L(x_1y_1z_1z_2)=569/3168$. The naively transferred matrix has nonzero off-diagonal entry $183787/3168$ and rank 7. This locates the failure before the specialization. [Bruzda–Friedland–Życzkowski, §6.4](https://arxiv.org/abs/1912.06854)

## Primary sources

- Chen–Friedland v2 Theorem 5 is $R(I_k\otimes W_3)=3k$. Theorem 10 proves $R(W_3\otimes W_3)=8$. Theorem 11 and (17) supply the nine-mode 20-term bound. Lemma 15 and Open Problems 16(3) have the stated implication and target. Open Problems 16(2) explicitly asks whether the four-mode grouping has rank eight. Its positive answer also fixes the five-mode value at eight by the inequalities in the question. [Grouping](GROUPED.md) · [Primary sources](PRIOR_WORK.md) [arXiv:1708.08578v2](https://arxiv.org/pdf/1708.08578)
- Canino–Casarotti–Santarsiero v1 Theorem 1.1 gives a partially symmetric upper bound for at least two blocks, with all $d_i\ge3$. Corollary 1.2 is the ordinary upper bound. Theorem 4.5 concerns partially symmetric border rank. [arXiv:2512.05828v1](https://arxiv.org/html/2512.05828v1)
- Both Zhu–Nie versions state the lower bound in the partially symmetric setting. The 16-page GitHub revision contains the general binary-monomial Theorem 8.1 and finite-character Proposition 8.2. In the current author-hosted nine-page paper the main lower bound is Theorem 1.1 and its scope remains partially symmetric. The fully separate ordinary-rank lower formula was not located in the examined primary sources. [Current author manuscript](https://katewenqizhu.github.io/assets/pdf/tensor-rank/2026-11/tr29-paper.pdf) · [Pinned GitHub revision](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)
