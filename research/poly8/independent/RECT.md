# Independent six-by-seven restriction proof

Over the binary field, the rectangular full product with six left and seven
right coefficients requires at least 19 bilinear products. This is the input
for ruling out repeated forms at length 20 in the seven-by-seven problem.
The checker was written from the [rectangular argument](../RANK.md#six-by-seven-and-the-form-of-a-twenty-term-algorithm). Its inputs
are the numerical certificate rows and the two stated variable substitutions.

From the repository root, compile the shared six-coordinate subset enumerator
and run the rectangle stage. For the proof of the individual restriction
bounds, also run the [seven-term base verifier](seven_bounds.py) and the
[quotient-space verifier](flats.md).

```sh
c++ -O3 -std=c++20 research/poly8/independent/six.cpp -o /tmp/poly-capacity
python3 -B research/poly8/independent/rect.py /tmp/poly-capacity
```

The profile enumeration and tight-space checks ran in 284 seconds of wall
time (101 seconds of user CPU time) under concurrent load on an Apple M4.

1. The checker constructs the 2,825 input spaces by extending each space by
   one representative from each nonzero coset. The map $a\mapsto xa$ embeds
   a rectangle domain in a seven-term domain and shifts the output one place.
   Reversal and translation give six invertible coordinate substitutions.
   Their actions on both products agree on every monomial pair. The 67
   additional rectangular certificate rows improve 360 actual domains.
2. If a rank-18 scheme has $d$ slots whose left forms vanish on a domain,
   the restricted scheme uses at most $18-d$ slots, so $d\le 18-L$ for
   its verified lower bound $L$. The full domain already has lower bound 18.
   The 63 hyperplanes permit two copies of each of the three evaluation
   forms and one copy of every other form. Their three outer products lie
   in the target slice space and are independent. Basis exchange can force
   all three at the same budget. The six dual substitutions induce all six
   permutations of the evaluation forms, so the number of repeated evaluations
   determines a representative repeated subset.
3. After fixing these slots the enumerator takes distinct remaining forms
   in increasing order and removes all further choices in every newly
   saturated annihilator. A prospective scheme obeys every inequality, so
   its sorted list survives each prefix. Recomputing the capacities of all
   completed profiles confirms 2,108 with no repeat, 265 with one fixed
   repeated evaluation, and none with two or three. The generated profiles
   coincide as sets with the published list, which is read only at the end.
4. Write $h=\dim(D\cdot V)$. On a domain $D$ with exactly $h$ active
   slots, the coefficient matrices span a space of dimension $h$ contained
   in the span of the $h$ restricted products. These spaces coincide.
   Dually the active output vectors belong to $D\cdot V$. For each
   active form $u$, the checker tests every seven-bit $v$ for membership
   of $u|_D\otimes v$ in the coefficient space. It intersects these sets
   and the output spaces across every tight domain. For a form repeated
   twice, dependence of its two right factors or of its two output vectors
   would combine those two slots at cost at most one, contradicting the
   known lower bound of 18. Thus the intersections must allow two independent
   vectors in that case.
5. All 2,373 candidates fail the right-factor test. Of these, 2,278 also fail
   the output test and 95 fail only the right-factor test. Counting both
   obstructions avoids dependence on which failure is reported first.
   Consequently rank 18 is impossible.

For example, the first published profile has non-anchor bitmask
`49c26899804` (hexadecimal) and no repeated anchor. Consider its left form
2, the coefficient of $x$. The tight domains with decimal polynomial basis
masks `(3,16)` and `(3,45)` both have dimension-two input and dimension-11
output. Their allowed right-form spaces intersect in the masks 0 and 14.
The tight domain `(3,44)` has output dimension 12 and excludes 14.
Thus no nonzero right partner for this particular slot is possible.
