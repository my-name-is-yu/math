# Three four-mode column states have Gaussian rank at least six

Work over any field of characteristic two. Let $S_i=\Lambda V_i$, where $V_i$ has dimension four, and let $T_i=1+E_i$ for a nonzero volume $E_i\in\Lambda^4V_i$. Write $r_t$ for the pure-spinor rank of $\Psi_t=\bigotimes_{i=1}^t T_i$ in $\Lambda(\bigoplus_i V_i)$. For $t\ge 2$,

$$
r_t \ge \min(2^t,r_{t-1}+2).
$$

Each $T_i$ has rank two. Its two coordinate monomials are pure, and the injectivity argument below excludes rank one. Since $2^t\ge 2t$ for $t\ge 1$, the recurrence gives $r_t\ge 2t$ for every $t\ge 1$. At two blocks it recovers $r_2=4$ directly, the result of the [earlier two-block proof](column-three-C6.md). At three blocks it gives $6\le r_3\le 8$. Both upper bounds come from expanding the product into coordinate monomials.

## Clifford operations and local contraction

For an $n$-mode space $V$, put $W=V\oplus V^*$ and $q(x+f)=f(x)$. Write $b$ for the polar form of $q$ and $c(x+f)$ for wedge by $x$ plus contraction by $f$. Thus $c(u)^2=q(u)I$ and $c(u)c(v)+c(v)c(u)=b(u,v)I$. For a nonzero spinor $s$, its annihilator $L_s=\{u:c(u)s=0\}$ is totally singular, hence has dimension at most $n$. Purity means equality.

If $q(u)\ne 0$, conjugation by $c(u)$ sends Clifford vectors to Clifford vectors, by the formula $v\mapsto v+q(u)^{-1}b(u,v)u$. Consequently $c(u)$ preserves purity. For $q(u)=0$, if $u\in L_s$ then $c(u)s=0$. Otherwise $L_s=L_s^\perp$ gives $\dim(L_s\cap u^\perp)=n-1$. This intersection and $u$ annihilate $c(u)s$ and together span an $n$-dimensional space. Thus $c(u)$ sends a pure spinor to a pure spinor or zero in every case.

To extract the coefficient of the vacuum on one mode, apply $c(d)c(e)$, where $e$ is its wedge generator and $d$ is its dual contraction generator. The result is the vacuum component of the spinor in the full exterior space. If this component is nonzero and pure, its annihilator contains $d$. The annihilator descends through $d^\perp/\langle d\rangle$ to an $n-1$-dimensional annihilator on the remaining modes. The extracted coefficient is therefore pure. Repeating this argument extracts a local vacuum coefficient on any set of modes.

Fix coordinates $e_1,e_2,e_3,e_4$ on one block with $E=e_1e_2e_3e_4$. Write $D_j=c(e_j^*)$, and let $\epsilon_I$ extract the coordinate coefficient indexed by $I$. The six bras $\epsilon_I$ with $|I|=2$ preserve purity up to zero when used to contract the block. Indeed, $c(e_j+e_j^*)$ toggles the $j$-th occupation, so these contractions reduce to local vacuum extraction. Another such bra is

```text
α₀ = ε_∅ + ε_12 + ε_34 + ε_1234.
```

It acts by local vacuum extraction after $(1+D_1D_2)(1+D_3D_4)$. For either factor $1+AB$, the operators $A,B$ are square zero and have zero anticommutator. The factor is its own inverse. Conjugation by $1+AB$ on a Clifford vector operator $C$ is $C+A\{B,C\}+\{A,C\}B$, with scalar anticommutators in braces. It therefore preserves the annihilator dimension. These seven even bras annihilate $T=1+E$ and are independent, so they span the hyperplane of even bras that annihilate $T$.

## A contraction that removes two terms

Write $W_i=V_i\oplus V_i^*$. For a pure spinor $s$ with annihilator $L$, the projection $U_i=\pi_i L\subseteq W_i$ satisfies $U_i^\perp=L\cap W_i$, since $L=L^\perp$. In particular $\dim U_i\ge 4$. If $\dim U_i=4$, then $K=L\cap W_i$ is maximal totally singular in $W_i$. Its common spinor kernel on the block is one-dimensional. Choose a basis $d_1,\ldots,d_4$ of $K$ and polar-dual vectors $e_1,\ldots,e_4$. Adding multiples of $d_j$ to $e_j$ makes each $e_j$ singular. Adding multiples of $d_k$ to $e_j$ for $j<k$ then makes the $e_j$ pairwise orthogonal, without changing their squares or their pairings with the $d_j$. On the local spin module the projections $c(d_j)c(e_j)$ commute. Their simultaneous eigenspaces for eigenvalues zero and one are isomorphic, since $c(d_j)+c(e_j)$ toggles the corresponding eigenvalue and preserves the others. The module has dimension $16$, so each of the $16$ eigenspaces has dimension one. Their common eigenvalue-one space is precisely the common kernel of the $c(d_j)$. Hence $s$ factors across block $i$, with a local pure spinor as its factor. If every local projection has dimension four, applying this fact in all blocks gives a product of local pure spinors.

The local linear map $\eta_i(u)=c(u)T_i$ is injective. Its wedge part on $1$ has degree one and its contraction part on $E_i$ has degree three, and each determines its input. Moreover, $u\mapsto c(u)\Psi_t$ is injective, since the outputs from different blocks lie in different block-parity subspaces. Thus $\Psi_t$ is never a single pure term.

Suppose a decomposition of $\Psi_t$ contains a term $s_1$ with some $\dim\pi_iL_{s_1}>4$. Choose $v\in L_{s_1}$ with $q(v_i)\ne 0$, where $v_i=\pi_i v$. This is possible because a totally singular space in $W_i$ has dimension at most four. For a second term $s_2$, choose $w\in L_{s_2}\cap v^\perp$ with $w_i=\pi_i w\notin\langle v_i\rangle$. Imposing $b(v,w)=0$ lowers the local projection dimension by at most one, leaving dimension at least three.

The operator $c(v)c(w)$ kills $s_2$. It also kills $s_1$ because the two Clifford operators commute. Its same-block contribution on block $i$ contains $c(v_i)c(w_i)T_i$, which is outside $\langle T_i\rangle$. Otherwise, applying $c(v_i)^{-1}$ would make $\eta_i(w_i)$ proportional to $\eta_i(v_i)$, contradicting injectivity. Choose one of the seven even bras above with a nonzero value on this same-block contribution. In the expansion of $c(v)c(w)\Psi_t$, contributions with exactly one operator on block $i$ have odd parity there, and contributions with neither operator on block $i$ have the unchanged local factor $T_i$. The chosen bra kills both kinds. The output is a nonzero multiple of $\Psi_{t-1}$. Each original summand gives a pure output or zero, and at least two outputs are zero. Thus this decomposition has at least $r_{t-1}+2$ terms.

## The case of products across all blocks

For a local spinor $s$ consider the matrix of $u\mapsto c(u)s$ from $W_i$ to $S_i$. Its rank is 8 for $T_i$, by injectivity, and 4 for each nonzero local pure spinor, by the annihilator dimension. The tensor product of these maps gives a matrix linear in the full spinor. Its rank on $\Psi_t$ is $8^t$, and its rank on each product of local pure spinors is $4^t$. Matrix rank subadditivity gives at least $2^t$ terms in a decomposition consisting entirely of such products. Together the two cases give the recurrence.
