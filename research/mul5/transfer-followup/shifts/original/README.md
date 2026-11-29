# All common shifts of the original six-input pair

Fix the original three prefix outputs `u,v,w`, let `p=u+w+e` and
`q=u+v+f`, and take any subset of quadratic returns
`pq+(p+l)(q+m)` with affine `l,m`. Keep the three prefix outputs and
the chosen returns. Write `U` for unrestricted multiplicative complexity
and `Q` for affine-product complexity. The six-input semantic flattening
result identifies the latter with minimum cost when every gate must have
degree at most two.

**C. Of 32,768 shift subsets, 287 have a gap of one and 32,481 have equal
optima.** The largest gap obtainable by varying these shifts and keeping
the prefix is one. The 32,768 subsets comprise 1,746 distinct output
spans modulo affine functions. Counts below count subsets, which may
represent the same span.

| Return dimension beyond the prefix | Subsets | `U = Q` | `U + 1 = Q` |
| --- | ---: | --- | --- |
| 0 | 1 | 1 at 3 AND | 0 |
| 1 | 15 | 15 at 5 AND | 0 |
| 2 | 108 | 82 at 6 AND | 26 at 6 vs 7 |
| 3 | 497 | 371 at 7 AND | 126 at 7 vs 8 |
| 4 | 1,662 | 1,527 at 8 AND | 135 at 8 vs 9 |
| 5 | 4,378 | 4,378 at 9 AND | 0 |
| 6 | 9,589 | 9,589 at 10 AND | 0 |
| 7 | 16,518 | 16,518 at 11 AND | 0 |

Output projections that omit some prefix functions and different choices
of `p,q` are separate questions.

## Reproduce the classification

Run `python3 verify.py` using Python 3.10 or newer. The verifier imports
only the standard library and does not call the C++ search program.

1. It enumerates all 4,096 pairs of homogeneous linear masks in six
   variables. A return is quadratic exactly when its full truth vector
   belongs to the space of affine and quadratic monomials. The test gives
   the zero shift and 15 nonzero admissible pairs. Adding constants `s,t`
   to the factors changes the return by `s(q+m)+t(p+l)+st`. The prefix
   and affine inputs provide the entire correction.
2. Let `W` be the target span modulo affine inputs, `d=dim(W)` and
   `r=d-3`. For each subset, the verifier finds a coefficient circuit
   containing its target and costing at most `d+2`. Each of the 1,546
   listed circuits is evaluated on all 64 assignments. A circuit can cover
   multiple subsets by omitting unrequested outputs.
3. For the lower bound, the verifier enumerates all pairs of independent
   linear factors. Their products give 651 distinct nonzero classes
   modulo affine functions. It tests whether the classes inside `W` span
   `W`. If so, `Q=d`. Otherwise, a circuit of size at most `d+1` would
   have to span an extension of `W` by one dimension. Its nonzero coset
   must contain one of the products. Grouping all 651 classes by their
   coset and adjoining each group in turn to the products inside `W`
   checks every possible extension. If one spans dimension `d+1`, then
   `Q=d+1`. Otherwise `Q≥d+2`. The cheapest covering circuit matches
   the lower bound for every subset.
4. The unrestricted upper bound is `d+1=4+r`. A circuit computes the
   prefix, `pq`, and one shifted gate for each member of a basis of the
   returns modulo the prefix and affine functions. Free XORs recover the
   other returns. The verifier checks the reusable master coefficient
   circuit and confirms that all shifted gates depend only on the three
   prefix gates and the inputs. The lower bound is `d`, since one AND
   adds at most one class modulo affine functions. If a circuit attained
   `d`, its gate classes would span exactly the output space, so every
   gate would be quadratic. Six-input flattening then implies `Q=d`.
   Consequently `U=min(Q,d+1)`.

## Coefficient tables

Each row of `coefficients.txt` gives the AND count, the ordered pairs of
six-bit linear factor masks for its gates (bit zero denotes `a`), and an
XOR mask for each output it covers. These masks index
`1,a,b,c,d,e,f,gate0,gate1,...` from the low bit. Output indices 0–2
are `u,v,w`. Indices 3–17 order the nonzero admissible shifts
lexicographically using integer masks for the two factors.

In `unrestricted.txt`, each gate has two masks in the full wire order,
including the constant and prior gates. The last row gives the 18 output
masks. The final 15 shifted gates can be selected independently to compute
any subset, and a basis of the returns suffices.

Regenerate the one-level coefficient table with the following commands.

```sh
c++ -O3 -std=c++17 generate.cpp -o /tmp/generate-shift-coverage
/tmp/generate-shift-coverage > /tmp/shift-coefficients.txt
python3 verify.py /tmp/shift-coefficients.txt
```
