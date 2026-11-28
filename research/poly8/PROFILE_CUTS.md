# Reusable restrictions on left profiles at seven terms

A left profile is the multiset of the 21 nonzero linear forms on the first
input of a proposed seven-term algorithm. A form is a seven-bit integer
whose bit 0 multiplies the constant coefficient. The normalized profile
contains the three evaluation forms 1, 64 and 127. All right forms and all
output coefficients are initially free. The product-span normalization is
[checked in Lean](CLAIMS.md#lean-kernel-checks).

## A rule that applies before the other slots are known

Let $D$ be a left input space with ordered basis $d_1,\ldots,d_k$. Write
$c_D(u)=(u(d_1),\ldots,u(d_k))$ and let $r_D$ be the number of left slots
with nonzero projection, counting multiplicities. A term with factors $u,v$
projects to the matrix $c_D(u)v^T$. The $r_D$ surviving matrices must span
all thirteen restricted coefficient matrices **and** the matrix of any
designated term. A certificate row $(D,c,r,B)$ proves that for every right
form $v$ in $B$, these targets cannot fit in the span of $r$ rank-one
matrices from the full $k$-by-7 pool. Thus if $c_D(u)=c$ and $r_D\le r$,
the slot with left form $u$ cannot use any $v$ in $B$. Duplicate occurrences
are counted separately. The projection implication is L in the packed
linear-map model. The finite exclusions are C.

The [45 reusable rows](proofs/rank7-profile-cuts.txt) cover all sixteen
previously excluded profiles. Among the saved rows, five profiles need
only two rows, nine need three, and two need four. Further left forms may
be chosen arbitrarily while the specified form and inequalities remain
satisfied. Reversal and translation give six simultaneous coordinate
orientations. Input exchange applies the same rule to right profiles.

For example, suppose 22 occurs and at least six slots vanish on
$D_1=\langle10,52,86\rangle$, while at least seven vanish on
$D_2=\langle24,34,78\rangle$. The respective budgets are 15 and 14.
For the slot with left form 22 the two survivor sets are

| Domain | Possible right forms after this row |
| --- | --- |
| $D_1$ | 1, 22, 23, 46, 47, 56, 57, 74, 75, 92, 93, 100, 101, 114, 115 |
| $D_2$ | 29, 39, 58, 78, 83, 105, 116 |

Their intersection is empty. This excludes **20,979,505,520,122,030,063**
normalized multisets by these two inequalities alone. Of these,
160,750,349,316,057,072 have distinct forms. The two annihilators partition
the 127 possible forms into categories of sizes 100, 12, 12, 3 (neither,
first only, second only, both). Removing one copy of each of 1, 22, 64, 127
uses 2, 0, 1, 1 from the categories. The verifier distributes the other
17 slots among the categories using combinations with repetition or ordinary
combinations, retaining only distributions satisfying both inequalities.
A direct three-bit enumeration checks the counting rule. The denominator
before other constraints is $\binom{144}{18}$ normalized multisets.
Different rules can count overlapping families.

## Two profiles escape every one-slot check through dimension three

The [two explicit lists of pairs](proofs/rank7-local-escapes.txt) give
21 independent product matrices each. One left profile is distinct. The
other contains 127 twice. Each includes the three diagonal evaluation
products. Both satisfy the saved one-sided capacities on every proper
left input space. For **every** slot in either example, the stated right
partner is held fixed over **all** 127 lines, 2,667 planes and 11,811
three-dimensional left input spaces. For each slot and domain the
augmented target has a cover of size at most the number of active slots.
The zero domain is automatic.

The [2,979 explicit local covers](proofs/rank7-local-covers.txt) use 2,580
representative domains. Their factors are encoded as $128c+v$ in hex.
The verifier enumerates actual subspaces from all independent two- and
three-element bases, checks the transformed matrices against the actual
coefficient slices, and requires that every subspace was visited. If a
cover uses fewer slots than the budget, the designated product can be
appended. On a line the whole matrix space has a seven-element elementary
basis. As a joint positive control the same code projects all 22 products
of the NIST scheme and checks all restricted slices against their span.

The local covers may differ between slots. These examples prove that the
whole collection of single-slot tests through dimension three, even with
the saved one-sided capacities, cannot exclude all normalized 21-slot
profiles. They give no full multiplication algorithm.

## A common right choice for all coefficient tests

For a binary linear functional $z$ on the 49 matrix coordinates, suppose
$z(H_t)=1$ for at least one full convolution slice. At least one selected
product must then satisfy $z(uv^T)=1$. Every such test must be hit by the
**same** selection of one right partner per slot. This implication holds
at every width. It includes testing a pair of inputs with nonzero product.
The abstract implication has a [Lean proof](MarkedRestriction.lean).

Using the [68 additional rows](proofs/rank7-joint-cuts.txt), this joint
condition excludes both escaping left profiles for arbitrary right
factors, including repeated factors, and arbitrary outputs.

| Left profile | Certificate of failure |
| --- | --- |
| Distinct | Input masks $a=108$, $b=40$ have carryless product 3808. In every slot active on $a$, every possible right partner vanishes on $b$. |
| 127 twice | For each of [32 functionals](proofs/rank7-repeat-separators.txt) a coefficient slice has odd pairing. Requiring at least one hit for each functional and exactly one right choice per slot gives a 405-variable, 12,439-clause CNF. A regenerated DRAT proves UNSAT. The two occurrences of 127 have separate choices. |

A second complete check on the repeated profile visits 671 nodes and 456
terminal exclusions. For each slot it reduces all output slices modulo the
span of the possible matrices of the other slots. Two distinct nonzero
residues cannot be supplied by one slot over F₂. A unique nonzero residue
restricts the slot to precisely that residue. Branching on a remaining
slot exhausts its choices. The same procedure accepts the known 22-product
scheme with its actual right factors. The general seven-term rank stays
**21–22**. The number of remaining profiles after all simultaneous
conditions has not been enumerated.

## Reproduce

From the repository root, run `./research/poly8/verify_all.sh` for the
pinned dependencies, positive controls, rederived rows, 6,442 independent
local exclusions, and the DRAT replay. To isolate these checks, start in
`research/poly8` with the pinned PySAT and drat-trim installed.

```sh
g++ -std=c++20 -O3 rank7_quotient.cpp -o /tmp/p7-quotient
g++ -std=c++20 -O3 rank_span.cpp -o /tmp/p7-span
python3 -B profile_cuts.py derive /tmp/p7-quotient > /tmp/p7-cuts.txt
cmp /tmp/p7-cuts.txt proofs/rank7-profile-cuts.txt
python3 -B verify_profile_cuts.py /tmp/p7-span
python3 -B verify_local_escapes.py
python3 -B right_separator_sat.py --cnf /tmp/p7.cnf --proof /tmp/p7.drat
drat-trim /tmp/p7.cnf /tmp/p7.drat -w
```

To test a new multiset, pass each slot, including repeated forms, to
`python3 -B profile_cuts.py apply`. To test the 32 common functionals
with the 68 joint rows, pass the list to `python3 -B right_separator_sat.py
--forms`. Satisfying these necessary conditions leaves the coefficient
span to be checked. The parent suite also runs the full proper-space
capacity check in `verify_rank7_sums.py --check-escape-capacities`.
