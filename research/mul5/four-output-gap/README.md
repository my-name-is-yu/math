# Four outputs suffice for a quadratic transfer gap

A quadratic map on six Boolean inputs with four independent outputs costs **six ANDs in a general circuit and seven when every gate must have degree at most two**. The three nonlinear intermediate gates of degree greater than two have the same high part. All 15 projections of this map onto three independent output forms have equal costs in the two models. Whether some other three-output map has a gap remains open in this work. [Claim register](CLAIMS.md)

## The circuit and the change that matters

Use inputs $a,b,c,d,e,f$, with XOR as addition and $x^2=x$. The following six products define the entire family. Form the first three and two free combinations:

```text
u = a(b+d)          v = (a+c)d          w = (a+b+c)(a+d) + a
P = u+w             Q = u+v
p = P+e             q = Q+f
```

The three remaining products are $h=pq$, $h_R=(p+a)(q+d)$ and $h_T=(p+b)(q+c)$. Put $R=h+h_R$ and $T=h+h_T$. The four-output counterexample is **$(P,Q,R,T+u)$**.

To see the cancellation, expand $P=ac+bd+cd$ and $Q=ab+cd$. In $R=pd+aq+ad$, the two copies of $acd$ cancel. In $T=pc+bq+bc$, the two copies of $bcd$ cancel. Thus the three high gates have the same part of degree at least three, including $abcd$. Cancelling a shared high part in this way is also how Obuchi's earlier five-output example saves its AND gate ([doi:10.5281/zenodo.24525440](https://doi.org/10.5281/zenodo.24525440)). A quadratic circuit can compute the same outputs using the three initial products and four more, because

$$R=w+a(c+f)+de,\qquad T+u=v+bf+c(a+b+e).$$

The three initial quadratic forms span a space $D$ of dimension three. Only the plane $\langle P,Q\rangle$ is output directly. Modulo that plane, the two possible corrections from $D$ to each return are $0$ and $u$. This gives exactly four spaces retaining the specified two core directions and the specified two independent returns, up to adding the core outputs to the returns.

| Outputs after $P,Q$ | General ANDs | Quadratic ANDs |
|---|---:|---:|
| $R,T$ | 6 | 6 |
| $R,T+u$ | 6 | **7** |
| $R+u,T$ | 6 | 6 |
| $R+u,T+u$ | 6 | 6 |

The untwisted space $\langle P,Q,R,T\rangle$ is contained in the earlier five-output example. Its first three listed outputs also belong to the new counterexample. Replacing $T$ by $T+u$ leaves exactly that three-dimensional intersection with the old space. In the general circuit $u$ is already available, so the change costs one XOR. It prevents a quadratic circuit from sharing enough products to keep the total at six. [Earlier five-output certificate, fixed revision](https://github.com/my-name-is-yu/math/blob/ef39d9a0c9869085e84c7a7bdbabaa87790b47cc/research/mul5/transfer-gap/certificate.json)

## Reproduce

```sh
./research/mul5/four-output-gap/verify.sh
```

The full command uses Python 3.10 or later and the pinned Lean 4.35.0-rc3 standard library. Pass `--python-only` to run all exact cost checks without Lean or network access. Coefficient tables, low-weight checks and quotient-plane checks take about one second. The three-output closure and coordinate checks take about nine seconds. [Circuits](certificates.json) · [Four-output checker](verify.py) · [Three-output checker](verify_projections.py) · [Lean witness](Witness.lean)

## The four-output lower bound

Let $V$ consist of the 15 squarefree quadratic coefficients on six inputs. Constants and linear terms are free. Let $S\subset V$ be the four-dimensional target. A product of affine functions has a decomposable quadratic part, with alternating matrix rank two if nonzero. The checker enumerates the 651 such forms and verifies this identification independently by multiplying actual affine truth tables.

**Reuse of quadratic wires.** If a gate computes $xy$ and $x,y,xy$ are quadratic or affine, the four indicators $xy,xy+x,xy+y,1+xy+x+y$ are all quadratic and partition the 64 inputs. One has weight at most 16. Checking every six-input quadratic function, including affine corrections, gives 2,605 functions of weight at most 16. Each is an affine product (zero included). The original gate can therefore be recovered from one affine product and old wires. Induction converts every semantic quadratic circuit to affine products at the same cost. This six-input weight test is part of the standalone verifier.

**Excluding six products.** No nonzero member of $S$ is decomposable. Six affine products spanning $S$ can therefore occupy at most two independent directions modulo $S$. With a single extra direction, the decomposables in one coset cannot span $S$. In a quotient plane with three nonzero labels, all candidate products lie in their three cosets. The quotient has dimension eleven. The checker visits all 698,027 planes and verifies the following complete list for planes containing at least six products.

| Number of candidate products | Rank of their span | Planes |
|---:|---:|---:|
| 7 | 4 | 15 |
| 7 | 5 | 72 |
| 9 | 4 | 10 |

A span with two independent quotient directions needs rank at least six to contain $S$. A plane with fewer than six available products cannot attain this rank. The checker also tests containment of the target directly in each of the 97 larger lists. For the other three family members, the corresponding one-dimensional quotient check excludes five products and the coefficient tables supply six.

**Excluding five general gates.** If all gates are quadratic, the preceding lower bounds apply. Otherwise the first non-affine gate is a product of two affine functions and contributes a quadratic direction outside $S$. A higher-degree gate contributes a further independent direction modulo all quadratic functions. Together with $S$ these require at least six directions modulo affine functions. Each AND adds at most one. This argument applies to all four members of the family.

## Three-output projections of the separated map

All 15 hyperplanes of $S$ were checked. For a normal written as a four-bit integer, bit order is $(P,Q,R,T+u)$ and a projected output coefficient vector is orthogonal to that normal. Normals 4, 8 and 12 give cost five in both models. The other twelve give cost six in both, with an explicitly verified invertible input substitution for each that takes its quadratic space to the representative with normal 1. [Upper circuits and input substitutions](three-output-projections.jsonl)

For the three easier spaces, a five-product circuit is given. The same one-extra-direction check excludes four quadratic gates. A four-gate general circuit containing a high-degree gate would need three target directions, its first product outside the target, and a high direction.

For the representative of cost six, every possible first product is outside the target $U$. Its 651 possible shadows give 621 distinct first-product classes modulo $U$. Four verified input substitutions preserving $U$ partition these classes into 34 orbits. The verifier checks every orbit edge and every class. Fixing a first product $d$ forces the full wire space to contain $S'=A+U+\langle d\rangle$, where $A$ consists of affine functions. A budget of five gates allows at most one more wire direction.

For each representative the certificate supplies $A\subseteq W_0\subsetneq S'$ closed under products that land in $S'$. The first gate $h$ outside $S'$ must be a product from $W_0$. For each resulting coset modulo $S'$, the verifier finds a certified $W_0\subseteq W\subsetneq S'$ for which all products in $W+\langle h\rangle$ that land in $S'+\langle h\rangle$ stay in $W+\langle h\rangle$. Induction on gate order excludes the circuit.

For the last check, two high factors reduce to a mixed product by $xy=x(x+y)+x$. For a mixed product $(h+v)q$ with $v,q\in W$, complementing $q$ if necessary brings a prospective new output into $S'$. A failure of closure would give $z\in S'\setminus W$ supported on $q$ with $hq=z+vq$. All such values are tested. The first-exit labels here may themselves be quadratic. [Closed-space certificates](first-product-barriers.json)

## Context and verification status

Mirwald and Schnorr proved transfer for one and two outputs. Boyar and Find discuss the general Boolean question in §4. An independently found five-output example with the same six-versus-seven gap was published earlier ([Obuchi, doi:10.5281/zenodo.24525440](https://doi.org/10.5281/zenodo.24525440)). The example above places a separation at four outputs. Its lower bound uses no external theorem or software library beyond the stated runtime. This AI-assisted artifact has not undergone human peer review. [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find, fixed author version](https://arxiv.org/abs/1407.6169v3) · [Published version](https://doi.org/10.1016/j.tcs.2018.02.023) · [License](../LICENSE) · [Citation](../../../CITATION.cff)
