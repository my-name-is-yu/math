# Transfer for three quadratic outputs on six Boolean inputs

**Every triple of quadratic Boolean functions on six inputs with independent quadratic parts has the same optimum in unrestricted XOR–AND circuits and in circuits made of products of affine inputs.** The latter are also valid semantic quadratic circuits. Constants, XOR and affine output corrections are free. An unrestricted AND may use any previous gate. The lower certificates allow all Boolean intermediate functions, including those of degree greater than two. [Claim register](CLAIMS.md)

| Exact minimum in both models | Three-dimensional quadratic output spaces |
|---:|---:|
| 3 | 33,839,290 |
| 4 | 13,930,990,521 |
| 5 | 189,869,670,480 |
| 6 | 5,551,549,440 |
| **Total** | **209,386,049,731** |

These are counts of distinct subspaces in fixed input coordinates. Each contains seven nonzero forms. Choosing a different output basis or adding affine functions preserves both complexities. The fixed-field arithmetic is over $\mathbb F_2$.

A counterexample with three independent outputs would therefore need **at least seven essential input directions modulo affine terms**. In fact if $K$ is the common radical of the polar forms, choose coordinates adapted to $K$. No quadratic monomial involves the coordinates in $K$. After affine output correction the map uses only $n-\dim K$ coordinates. Restriction to a complementary subspace and substitution back into the original inputs preserve each optimum. The theorem applies when $n-\dim K\le6$, padding unused inputs when necessary. The general three-output question with more essential inputs remains open here.

## Reproduce

From the repository root, with Python 3.10+, a C++20 compiler and the pinned Lean 4.35.0-rc3 toolchain:

```sh
./research/mul5/triple-transfer/verify.sh
```

Local replay took about 48 seconds. Use `--finite-only` for all exact cost results without Lean. Both modes use the standard libraries and run offline. The Lean declaration checks the uniform identity for the second family below. The full six-input theorem is a level C finite certificate. [Upper and coverage checker](verify_cover.py) · [Independent unrestricted lower checker](lower.cpp) · [Verification driver](verify.py)

## What the six gates can output

For the preceding four-output counterexample let $P,Q$ be the two core outputs, $R,T$ the two quadratic returns and $u$ the retained core product. Evaluating **all 64 gate combinations** and removing affine parts gives exactly the 32 words of $\langle P,Q,R,T,u\rangle$. Their generators in the lexicographic order $01,02,\ldots,45$ of variable pairs are $578,513,4693,1827,5$. In the three high gates, the same nonzero high part cancels exactly when an even number are selected. [Original gate formulas, fixed revision](https://github.com/my-name-is-yu/math/blob/52b088625f9db7dd8c0fe6c113fe3eb19d07962d/research/mul5/four-output-gap/README.md)

Of its 155 three-dimensional subspaces, 15 belong to the old five-output space and 15 to the separated four-output space. One belongs to both. The 126 newly covered subspaces have exact costs 3 (one space), 4 (18), and 5 (107). Each has its own optimal circuit with all factors linear in the inputs. Over all 155, the distribution is 3 (one), 4 (18), 5 (124), 6 (12). The six-input theorem explains transfer even for histories with a different number of high directions. [126 coefficient tables](new-readouts.jsonl)

## Why the six-input census is exhaustive

The 15 squarefree quadratic coefficients form a vector space $V$. Starting from the zero subspace, the checker extends an ordered chain $0<U_1<U_2<U_3$ by one dimension at a time. Over $\mathbb F_2$ each extension is uniquely specified by a nonzero vector of $V/U_i$. At each node it enumerates **all** those quotient vectors. It groups them only using supplied invertible substitutions on the six inputs whose actions preserve the current subspace. The action is computed from monomial truth tables, including verification of the discarded affine correction. Every vertex is visited, overlaps between representative orbits are rejected, and a path of valid changes carries each child to its representative. A generating set for the full stabilizer is unnecessary.

At the last level 1,328 flags remain. A further explicit input change for each takes its output space to one of 144 targets. The checker tests each equality of entire eight-element spaces. These are sufficient representatives; their pairwise inequivalence is not required. Each target circuit uses linear input forms, restores the affine terms at the outputs, and agrees on all 64 inputs. Multiplying the orbit lengths along the path counts the original flags. Each three-space contains $7\cdot3=21$ flags, giving the table above. Its sum also equals $(2^{15}-1)(2^{15}-2)(2^{15}-4)/(7\cdot6\cdot4)$. [Flag data](flags.jsonl) · [Terminal changes](changes.jsonl) · [Circuits](circuits.jsonl)

## How unrestricted lower bounds are checked

Work directly with 64-bit truth tables. Let $A$ be the space of all affine functions. Suppose the final wires must contain an ambient space $S$ of dimension $d$ modulo $A$. A circuit of $b$ ANDs has at most $b$ wire directions modulo $A$. For each representative the checker excludes one less than its supplied upper budget. Thus $b-d$ at the root ranges from $-1$ to $2$.

- If $b<d$, dimension suffices. Otherwise a record gives $A\subseteq W_0\subsetneq S$, checked closed under every product of its wires that lands in $S$. A circuit staying in $S$ misses part of $S$.
- If there is a first exit, its value is a product of factors in $W_0$. Enumerate all its cosets $h+S$. Complementing factors changes a product only by old wires. With two spare directions the proof contains a separate one-spare record for **every** such exit, in the new ambient $S+\langle h\rangle$. The first exit may be high-degree even if an earlier quadratic gate is already in the target.
- With one spare direction the final ambient is $S+\langle h\rangle$. The certificate supplies a short list of proper $W$ between $W_0$ and $S$. For each possible first-exit class one of the spaces $W+\langle h\rangle$ must be closed under products landing in the final ambient. Its intersection with $S$ is only $W$, which gives the contradiction by induction over gates.

Here is the closure test. For products of two factors from $W$, the checker tests membership in $W$ for values in $S$, and in $h+W$ for values in $h+S$. This also accounts for different first-exit representatives. The identity $xy=x(x+y)+x$ reduces two factors in $h+W$ to a mixed product. For a mixed product $(h+v)q$, complementing $q$ if needed moves its value to $S$. Failure would require $z\in S\setminus W$ supported on $q$, with $hq=z+vq$. The checker tests these equalities on the entire cube. It may skip $q$ of weight below twice the minimum outside weight because $z$ and $z+q$ would be disjoint outside words supported on $q$. None of these arguments impose a degree bound. [Lower proof records](lower.cert) · [Checker](lower.cpp)

The proof stream follows the order of the 144 circuit headers. Each header contains the three form words and the claimed cost. A subspace mask has bit $i$ set for subset-sum $i$ of the current ambient generators modulo $A$. A zero-spare record gives the initial mask. A one-spare record gives that mask, a count and the listed barrier masks. A two-spare record gives the initial mask, a count and a truth-table representative followed by a one-spare record for each exit class. The checker binds all headers to the upper circuits and rejects missing, repeated or trailing data.

## A different cancellation mechanism

Take arbitrary affine input forms $a,b,c,d,e,f,g,z$ on any Boolean cube. Fix six Boolean coefficients and write $s=\alpha c+\beta d$, $t=\gamma a+\delta b$ and $t'=\eta a+\theta b$. Start with $u=ab$, $v=cd$, $p=u+e$, $q=v+f$, $q'=v+g$, then compute four further gates

$$H=pq,\quad J=pq',\quad K=(p+s)(q+t),\quad L=(p+z)(q+q'+t').$$

The two returns are $H+K$ and $H+J+L$. They share a gate and, in the seven-input specialization below, use two independent high directions. Boolean absorption gives

$$H+K=(\alpha+\beta)v+(\gamma+\delta)u+s(f+t)+et,$$
$$H+J+L=(\eta+\theta)u+z(f+g+t')+et'.$$

Consequently the whole output space spanned by $u,v$ and both returns is available with at most six affine products, for every affine substitution in any arity. The identity is kernel checked pointwise with all six coefficients quantified. This is a same-budget rewrite of this family. [Lean declaration](TwoDirections.lean)

For a genuinely seven-input test set $z=d,s=c,t=a,t'=b$ and take $a,\ldots,g$ independent. The last four gates have high parts $h,j,h,h+j$ with $h,j$ independent. Among all 15 three-output projections the exact common optimum is four for two and five for thirteen. Upper circuits are checked on all 128 inputs. For each projection, restricting to an explicit six-dimensional hyperplane yields a certified unrestricted lower bound matching its upper cost. The projection with normal 3 has zero common polar radical, so it uses all seven input directions even after affine corrections. [Seven-input circuits](seven-input.jsonl) · [Specialization and restriction checker](verify_family.py)

## Prior work and status

Mirwald and Schnorr established transfer for one and two quadratic outputs in arbitrary arity. Boyar and Find discuss the general Boolean question in §4. The NIST six-variable census concerns functions with a single output. This artifact covers independent triples and has no dependency on their lower bounds or on Morse's Lean modules. It was developed with AI assistance and has not undergone human peer review. [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find, fixed version](https://arxiv.org/abs/1407.6169v3) · [Six-variable scalar census](https://doi.org/10.1007/s12095-018-0297-2)
