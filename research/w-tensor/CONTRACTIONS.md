# Contraction and Chen–Friedland's Lemma 15

Use the ordered basis $e_0,e_1$ and interpret $(a,b)$ as a complex-linear functional with values $a,b$ on that basis. Contracting the first mode of $W$ gives

$$
M(a,b)=
\begin{pmatrix}
b & a \\
a & 0
\end{pmatrix},
\qquad
\det M(a,b)=-a^2.
$$

If $v=v_0e_0+v_1e_1$ and $v_1\ne0$, choose $(a,b)=(v_1,-v_0)$. This functional kills $v$ and gives $\det M=-v_1^2\ne0$.

Suppose $W^{\otimes3}$ has a decomposition into $r\le16$ nonzero pure terms in the nine separate modes. At least one term has first-mode factor with $v_1\ne0$. Otherwise contracting with $e_1^*$ would kill the whole decomposition, but the target would contract to $e_0\otimes e_0\otimes W\otimes W\ne0$. Choose such a term and use the cofactor functional above. Each surviving term is still pure on eight separate modes, with its scalar coefficient absorbed in any remaining vector. The contracted target is $M(a,b)\otimes W\otimes W$, equivalent to $U$ by acting on one remaining matrix mode with $M(a,b)^{-1}$. Thus $R(U)\le r-1\le15$ under the hypothetical decomposition. In particular $R(U)=16$ implies $R(W^{\otimes3})\ge17$.

The same argument gives the unconditional inequality $R(W^{\otimes3})\ge R(U)+1$, by applying it to a minimal decomposition of any length. The coordinate calculation and the rank-one term rule are checked in [Contraction.lean](Contraction.lean). [Chen–Friedland, Lemma 15](https://arxiv.org/pdf/1708.08578#page=9)

In the notation of Lemma 15 of the arXiv v2 paper, the first basis vector is $e_1=|0\rangle$ and the second is $e_2=|1\rangle$. The printed proof picks a factor $a\not\parallel e_2$. Taking $a=e_1$ and $\phi=e_2^*$ meets that condition and gives a rank-one contraction of $W$. The condition used above is $a\not\parallel e_1$ in the paper's basis. It ensures $\phi(e_1)\ne0$ and hence an invertible contraction. [Chen–Friedland, Lemma 15, v2](https://arxiv.org/pdf/1708.08578v2#page=9)
