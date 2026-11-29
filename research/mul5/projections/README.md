# Output projections of the six-versus-seven example

**The gap disappears on every nonzero proper output subspace of this map.** On each of the 372 subspaces, a circuit made entirely of products of linear inputs attains the minimum over unrestricted circuits. Thus the five independent outputs are all needed for this particular separation. This computation leaves the transfer question for other three- and four-output maps open. [Five-output example and original proof](../transfer-gap/README.md)

## Exact results

| Independent outputs | Subspaces | Exact AND counts (number of subspaces) |
|---:|---:|---|
| 1 | 31 | 1 (3), 2 (28) |
| 2 | 155 | 2 (3), 3 (40), 4 (112) |
| 3 | 155 | 3 (1), 4 (18), 5 (136) |
| 4 | 31 | 5 (3), 6 (28) |

Write the original outputs as $(g_1,g_2,g_3,R,T)$, where $R=g_4+g_5$ and $T=g_4+g_6$. Let $D$ be the span of the first three outputs. The two remaining coordinates record the independent quadratic returns after the first high-degree gate. For a projected space $U$, the number of independent return directions is $\dim((U+D)/D)$.

- In dimension four, precisely $D+\langle R\rangle$, $D+\langle T\rangle$, and $D+\langle R+T\rangle$ cost five. All 28 spaces retaining both return directions cost six. In particular, deleting any one of the three original core outputs gives six in both models.
- In dimension three, $D$ costs three. Exactly 18 spaces cost four. Each retains one return direction and contains two of the three individual $g_1,g_2,g_3$. The remaining 136 spaces cost five, including all 112 retaining both return directions.

The checker verifies those criteria on the actual subspaces, including linear mixtures of the original outputs. An invertible change of output basis costs only XOR gates.

## Reproduce

From the repository root, run the following with Python 3.10 or later. It uses the standard library and requires no network access.

```sh
python3 -B research/mul5/projections/verify.py
```

**Verification level C.** The checker reads the original coefficient table, evaluates its six sequential ANDs on all 64 inputs, and checks a separate depth-one upper circuit for each projected basis. It independently enumerates the one- and two-dimensional spaces by generators and the three- and four-dimensional spaces by annihilating normals. It rejects a repeated or missing subspace. A local replay took 52 seconds. The lower bound applies directly to XOR–AND circuits with free affine functions and arbitrary reuse of previous gates. Its only input from the original example is the coefficient table. The projection results have not undergone human peer review and were obtained with AI assistance. [Verifier](verify.py) · [Certificates](certificates.jsonl) · [Original coefficients](../transfer-gap/certificate.json)

## Why the lower certificate covers unrestricted circuits

Work in the space of truth tables on six bits. Write $A$ for all affine functions, $U$ for the projected quadratic target and $S=A+U$, with $d=\dim U$. A circuit with $b$ gates spans at most $b$ directions modulo $A$. To disprove an improvement on the supplied upper count, the budget in this census is always $b<d$, $b=d$, or $b=d+1$.

1. For $b<d$, dimension alone excludes the circuit. For the other two budgets the certificate gives a proper subspace $A\subseteq W_0\subsetneq S$. Direct multiplication checks that every product of two members of $W_0$ landing in $S$ lies in $W_0$. Thus a circuit staying inside $S$ misses part of the target. This settles $b=d$.
2. With one spare direction, take the **first** gate $h$ outside $S$. Its factors lie in $W_0$. The final wire space must equal $S+\langle h\rangle$, since it contains both and its dimension allows exactly one extra direction. Enumerate products of pairs in $W_0$ to obtain every possible nonzero class of $h$ modulo $S$. This includes quadratic and higher-degree exits.
3. For each class, the certificate supplies candidate subspaces $W$ with $W_0\subseteq W\subsetneq S$. The checker accepts the class only when $W+\langle h\rangle$ is closed under every product landing in $S+\langle h\rangle$. It then contains every wire by induction, yet its intersection with $S$ is only $W$. Any two possible first exits in the same class are checked to differ by an element of the accepted $W$.

To check closure, first enumerate products of two low wires in $W$. Their values in $S$ must belong to $W$ and those in $h+S$ must all belong to $h+W$. It suffices here to enumerate factors vanishing at the origin, since complementing either factor changes the product by an old wire.

For the remaining products, two high factors reduce to a high and a low factor by $ab=a(a+b)+a$. A mixed product is $(h+v)q$, with $v,q\in W$. If its value lies in $h+S$, complement $q$ and add back $h+v$. A failure therefore has a witness $z=(h+v)q\in S\setminus W$. Such a $z$ is supported on $q$. For each $q\in W$ and each supported $z\in S\setminus W$, the checker excludes the exact equality $hq=z+vq$ by evaluating the possible restrictions $vq$. It tests both polarities of $q$. The cases $q=0,1$ give existing wires. This argument places no degree restriction on $h$.

## Certificate encoding and construction

Each JSON line describes one subspace. In `basis`, a five-bit mask selects the XOR of original outputs. A pair in `gates` selects two linear forms on the six inputs. Each row of `outputs` selects an XOR of inputs (bits 0–5) and product values (bits 6 onward). In `initial` and `barriers`, bit $i$ means that output combination $i$ belongs to the subspace modulo $A$. The verifier adds all affine functions. A null initial space marks a dimension-only lower bound.

To construct the upper tables we enumerated the 651 nonzero products of two linear forms modulo affine functions. We grouped them by their residue modulo the target and tested spans using up to two independent extra residues. Linear terms from overlapping factors were restored at the outputs. To construct the lower tables we repeatedly added products in each proposed final wire space until its reachable subspace stabilized. The verifier checks the published subspaces as closure witnesses and performs no circuit synthesis.

[MIT license](../LICENSE) · [Citation metadata](../../../CITATION.cff)
