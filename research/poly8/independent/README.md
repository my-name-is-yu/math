# Rechecking the general rank exclusions

Run `./research/poly8/independent/run.sh` from the repository root with Python 3.12 and a C++20 compiler. It builds its three binaries and intermediate tables in a fresh temporary directory. The same replay runs inside `verify_all.sh`.

The implementations in this directory were written for this audit from the mathematical description in [RANK.md](../RANK.md), without reading or importing the earlier verification or search programs. They share the mathematical reductions and use the repository's raw coefficient and restriction data. A proposed lower bound in those data must pass its own check before it is used in a subsequent exclusion. Reusing the same mathematical argument leaves its written implications open to review.

| Stage | What is verified | Evidence |
|---|---|---|
| Five-term control | At budget 12, every one of the 56,420 admissible sets of left forms violates the distance condition. A separate code enumeration rejects all 65,536 residual lifts. The 13-term upper construction passes 225 identities. | [Calibration](five.md) |
| Symmetries | Swapping inputs exchanges their roles. Simultaneous reversal and translation preserve multiplication. The six coordinate changes induce every permutation of the three evaluation points. The same change acts on both sides. | [Exact action checks](symmetry.py) |
| Six-term restriction bounds | Starting from the numbers proposed in Wang's table, the checker proves all 547 orbit representatives by output dimension or a fresh multiset enumeration, then matches their union to all 2,825 actual spaces. | [Construction and coverage](wang.md) |
| Six-term exclusion | All eight choices of duplicated evaluations give 3,363 oriented profiles. Every orientation is tested. Only two remain, and neither can supply the coefficient of $x$ in $x\cdot1$. | [Exhaustive enumeration and upper witness](SIX.md) |
| Seven-term restrictions | The 4,698 base restriction records are replayed on the convolution slices. A further 1,172 quotient bounds and 18 multiset bounds restrict the allowed triples and quadruples. The same quotient checker also proves 67 bounds for the rectangle. | [Capacity proof](seven_bounds.py) · [Quotient-space proof](flats.md) |
| Rectangle | At budget 18, all 2,373 eligible profiles for the six-by-seven product fail a tight-space test. Thus an evaluation hyperplane in the square needs at least 19 products. The other 124 hyperplanes already have this lower bound. A length-20 scheme for the square must have distinct left forms, and independently distinct right forms. | [Exclusion of the rectangle](RECT.md) |
| Seven-term exclusion | After three mandatory evaluations there would be 17 distinct forms. Their pair sums require intersecting zero-sum quadruples. The checker reconstructs 1,004 permitted quadruples in 187 orbits, then exhausts 362,390,621 completion nodes from 12,560 inequivalent intersecting seeds. No set of 17 survives. | [Counting argument and final set check](SEVEN.md) |

For the rectangle, the original proof assigns each failed profile to its first detected obstruction. Testing both conditions on every profile shows that all 2,373 fail the right-factor condition and 2,278 of them also fail the output condition. The two classifications agree on the empty survivor set.

These arguments exclude all schemes at the tested budgets. When an argument assumes exactly a given length it either proves that smaller lengths are already impossible or extends a rank-one generating basis to the stated budget before specializing. At seven terms the known 22-term construction gives an upper bound. Length 21 remains undecided.
