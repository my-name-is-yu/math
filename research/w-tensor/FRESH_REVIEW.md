# Independent review at fbe7b32

Three AI review sessions began without chat history and used separate working directories. They reviewed the pinned versions of DICKE.md, GROUPED.md and FIELDS.md. Their notes and exact computational controls are independent of the previous review at a562a01.

| Scope | Severity | Finding and action |
|---|---|---|
| Dicke right-test correction and mixed block degrees | Minor exposition | No verified mathematical error. The corrected right terms still pair to zero with left extras because the subtracted basic right terms already pair to zero. Distinct hinge products have at least $b+1$ distinct variables. A balanced block contributes only the basic matrix. The revised proof writes the coefficient functional explicitly. |
| Mode grouping | Minor exposition | No verified mathematical error. The side coefficients are linear evaluations of arbitrary grouped vectors. Only hinge coefficients are divided out. The coefficient identity now appears explicitly, including its validity with zero side-vacuum coefficients. |
| Rational interpolation and binary-field coverage | No findings | Independent Vandermonde interpolation covered no-sample and threshold cases, including poles in characteristic two. Independent RREF enumeration checked all candidate minima for binary-field rank nine. Sylvester's inequality and the rank-nine contraction counts were rederived. |

The Dicke reviewer checked local pairings in $\mathbb F_2,\mathbb F_3,\mathbb F_{101}$ for four different degree/excitation pairs and verified three mixed character sums. The grouping reviewer reproduced the 203 partitions, the published rank-seven control, and an exact grouped $I_2\otimes W_4\otimes D_{5,2}$ example of rank 28 in the test matrix, including zero side-vacuum coordinates. The independent coefficient-field enumeration was incorporated as a checker for the recorded minima. None of these reviews is human peer review or a replacement for kernel verification of the written general theorems.
