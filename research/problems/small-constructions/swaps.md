# Reducing the Branching Factor for Swaps

## From One Bit to All Bits [P]

Let $n=2^\ell$. The identity $I$ connects $s=v$ and $u=t$, while the swap $P$ connects $s=t$ and $u=v$. Let $W$ be a real $2\times2$ matrix and set $S_W(s,u;v,t)=W(s,t)W(v,u)$. Let $E,X,Z,J$ denote, respectively, the identity matrix, the bit-flip permutation matrix, $\operatorname{diag}(1,-1)$, and $ZX$. These four matrices are orthogonal under the Frobenius inner product and each has squared norm $2$. Completeness in the four-dimensional space gives
$$
2I=P+S_X+S_Z+S_J,\qquad S_E=P.
$$
Thus $D=I-P/2$ is half the sum of the three terms. The manuscript’s $C=I-P$ is $D-P/2$. Each $S_W$ is the permutation $t=s\oplus f,\ u=v\oplus f$ multiplied by two unary sign factors. The two incident edge weights $w_1(s,z),w_2(t,z)$ can be multiplied together into a single table indexed by $s$ and $z$. All outer factors still depend on at most two variables each. This argument uses edge weights of arbitrary sign and characteristic zero.

The operator $T$ in §4 of the manuscript is a linear combination of products with $C$ in $h\le d=\lfloor\eta\ell\rfloor$ of the $\ell$ bit positions and $P$ in all other positions. Expand each $C=D-P/2$ as a binomial and first group terms by the set of positions in which $D$ is selected. The resulting coefficients depend only on the size of that set. Thus the same $T$ can be expressed using at most
$$
 M_3=\sum_{h=0}^d {\ell\choose h}3^h
$$
signed permutations. Simply replacing each occurrence of $C$ by four terms does not yield this count. Since $T$ is unchanged, the original proof’s construction costs for the low-rank term $R=I-T$, the change of basis, and the projection all carry over. The coefficients can be computed by a binomial transform in $\operatorname{poly}(\ell)$ time. For integer inputs, the denominators introduced are powers of $2$ with bit length $O(\operatorname{poly}(\ell))$. In the recursion with nine fixed roles, the bit complexity does not change the exponent.

## Comparison with the Manuscript’s Constants [P + External]

For $0<\eta<1/4$, let $B_b(\eta)=H_2(\eta)+\eta\log_2 b$. The exponent in the term count decreases from $B_4$ to $B_3$, a difference of $\eta\log_2(4/3)$. In the original equation (12), which handles two wedges simultaneously, the branching exponent decreases by $2\eta\log_2(4/3)$. For example, at the single choice $\eta=1/16$, the decrease is $0.051879\ldots$. This figure is not the difference between the final clique exponents.

Using the same published tail bound $\delta=\eta^2/4$ (absorbing any necessary correction into the $o(1)$ in the exponent), the same equation (12), and the same sparse basis, we can compare the guaranteed exponent savings for nine roles strictly. Set $A_0(b)=1$, and define $A_m(b)$ as the maximum of $\min\{\eta^2/4,A_{m-1}(b)-2B_b(\eta)\}$ over $0\le\eta\le1/4$. At every stage, the two curves intersect at exactly one interior point (at $\eta=1/4$, $2H_2(1/4)>1$). Since $B_3(\eta)<B_4(\eta)$, the intersection shifts strictly to the right, and $A_m(3)>A_m(4)>0$ for $m\ge1$. The comparison is with **the value obtained by optimizing $\eta$ while holding fixed the bound given in equation (12) of the manuscript**. Theorem 1.1 does not specify a numerically optimal constant. A comparison with the existing algorithm as a whole, after optimizing the matrix multiplication implementation, sharpening the tail bound, and optimizing the induction edge by edge, remains open.

For $k=9t$, grouping into nine roles and normalizing gives a guaranteed saving of $A_{36}(3)/9$. For other $k$, assigning the remaining $k\bmod 9$ vertices first incurs an $O(1)$ loss in the exponent. Thus the improvement for nine fixed roles extends to all sufficiently large $k$. Repeating the grouping into nine roles at any number of levels leaves the guaranteed ratio unchanged. Indeed, with $t$ vertices per group, the label exponent and the number of roles both scale by a factor of $t$, so their ratio is invariant.
