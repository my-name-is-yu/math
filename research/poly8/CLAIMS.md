# Claims and verification levels

**L** means the Lean kernel checked the formal statement. **C** means a
standalone checker or proof replay verifies the claim. **P** means a
mathematical argument is supplied in prose. A timed or incomplete experiment
is recorded in the [historical notebook](archive/RESULTS.md). The [publication overview](README.md) and [independent proof replay](independent/README.md) summarize the main claims.

Run the complete verification suite from the repository root:

```sh
./research/poly8/verify_all.sh
```

## Main results

| Level | Statement | Evidence |
| --- | --- | --- |
| **C** | The general bilinear rank of six-term full multiplication over F₂ is **17**. | A replay of 547 restriction-orbit proofs, independent verification of all 3,149 profiles, a missing coefficient in each of the two final orientations, and all 396 identities for the 17-product upper bound. [Exact proof](RANK.md#exact-rank-17) |
| **C** | The general bilinear rank of seven-term full multiplication over F₂ is **21 or 22**. | The 19-product test takes about 6 s. The 20-product test uses the rectangular certificate, 1,190 strengthened restrictions and 187 orbits of additive quadruples. The independent final set search takes 7 min of CPU time. The upper certificate satisfies all 637 identities. [Proof and commands](RANK.md#excluding-twenty-products-by-pair-sums) |
| **C** | The general rank of the six-by-seven full product is at least **19**. Any seven-term rank-20 algorithm has distinct left forms and distinct right forms. | The rectangular certificate checks 67 quotient exclusions, the coverage of 2,373 profiles and a tight-space obstruction for each. `verify_rect67.py` took 118 s. [Proof and commands](RANK.md#six-by-seven-and-the-form-of-a-twenty-term-algorithm) |
| **L** | In each of the 6×6, 6×7, 7×7 and 8×8 product-span problems, the three evaluation matrices can be included simultaneously at the original budget, keeping the other generators from the original list. | `RankExchange.{six,rectangular,seven,eight}_normalize`, instantiated on the actual convolution slices. |
| **L** | Every eight-term scheme with at most $r+2$ products induces a seven-term scheme with at most $r$ products. In particular the checked exclusion of seven-term budget 20 implies exclusion of eight-term budget 22. | `RankExchange.eight_to_seven` and `eight_excludes_22`. The transfer is L, its seven-term premise is C, and the resulting interval 23–26 is C. |
| **L** | A linear projection of a product span covers the projected outputs and any marked term within its number of active slots, counted with multiplicity. A linear functional vanishing on all chosen terms vanishes on their span. | `RankExchange.MarkedRestriction.{active_length,marked_local_cover,separator}`. The numerical applications have level C. |
| **L** | For every $m>0$, $M(6m)\le17M(m)+82m-26$, $M(7m)\le22M(m)+103m-30$, and $M(8m)\le26M(m)+137m-37$. | The saved two-input XOR gate schedules and their arbitrary-length transfer. $M$ counts two-input XOR and AND with free wiring and signal reuse. [Model and comparison](LINEAR.md) |
| **L** | For every $m>0$, the refined circuits give $M(6m)\le17M(m)+80m-25$, $M(7m)\le22M(m)+101m-29$, and $M(8m)\le26M(m)+133m-36$. The $-36$ bound is `PolyCircuit.Jet8.bound`. The fixed NIST eight-term matrices yield $26M(m)+133m-34$ (`PolyCircuit.P8.reduced_bound`). | `PolyCircuit.P6.reduced_bound`, `P7.reduced_bound`, `P8.reduced_bound`, and `PolyCircuit.Jet8.bound` build on actual gate schedules; corresponding transfer theorems construct a circuit from any correct child. [Circuits and depths](LINEAR.md) |
| **C** | The fixed eight-term input matrix $T$ has XOR complexity **24**. | An exact-synthesis CNF at budget23 and checked DRAT, plus two verified 24-gate schedules. This refers to the $T$ of the saved NIST scheme. [XOR synthesis](LINEAR.md#sat-による固定行列のゲート下界) |
| **C** | Explicit full-product circuits give $M(96)\le6,942$ and $M(128)\le11,166$. | Independent symbolic composition with the pinned Yale base circuits checks 1,760,256 and 4,177,920 coefficients and both gate counts. [Gate table](gates_to_512.csv) |
| **L** | In each of the two remaining six-term profile orientations, a term with nonzero left $x$-coefficient and right constant coefficient cannot supply the missing $x$-coefficient. | `Rank6Last.lean` independently computes the tight output spaces and checks both finite cases. The complete rank proof is C. |
| **C** | In every seven-term 21-product decomposition, at least five output vectors have nonzero coordinates at multiple places in each of nine specified CRT frames. | All 11,358,880 one-sided multisets per representative frame, every relative order and 614 concrete component exclusions. [Definitions and replay](RESIDUALS.md#local-sections-and-coverage) |
| **C** | For either representative frame, five shared pairs drawn from a common five-element subset of the 40 seed pairs, with any right permutation, cannot complete a 21-product scheme with sixteen pure outputs. | 78,960,960 labelled choices per frame; independent component exclusions for all 6 and 14 survivors. [Five-slot replay](RESIDUALS.md#five-shared-slots-from-the-seed-factors) |
| **C** | Every fixed residual on at most five slots in each of the three published seed tables retains its original rank. For the NIST seed this holds through eight slots. With arbitrary output refitting on the retained terms, at least eight original NIST input products must change. | Three full coefficient tables, all small residuals, the earlier outside-dimension bound, and all 319,770 eight-subsets. [Residual search and exact scope](RESIDUALS.md#fixed-residual-tensors) |
| **L** | Seven rank-one matrices cannot cover the projected slices of the unique critical NIST eight-slot residual with the remaining triples fixed. | `RankExchange.ResidualSeven.no_seven` on the coefficient table; three minors on an explicitly checked 7-space. [Formal statement](ResidualSeven.lean) |
| **C** | Every symmetric eight-term 25-product scheme needs at least six outputs with support at multiple places in each of seven CRT frames. | All 9,342,250,176 five-form multisets per representative frame, the common-coordinate coverage and twelve exact local exclusions. [Proof and commands](RESIDUALS.md#transfer-to-symmetric-eight-term-multiplication) |
| **C** | In both rank-26 CRT layouts at eight terms, a general 25-product scheme must use at least two input product matrices outside the full span of local matrices, even with unrestricted outputs. The same condition holds for seven terms at 21 products in the standard CRT layout. | The local tensor blocks form a direct sum; all 65,025 or 16,129 rank-one matrices are classified. `python3 -B verify_local_inputs.py /tmp/p7-raw` takes about 2 s. [Cross-size check](RESIDUALS.md#local-input-products-with-arbitrary-outputs) |
| **C** | In each of six eight-term CRT frames, any scheme using at most 25 products needs at least **four** input matrices outside the CRT-local span, allowing independent left and right forms and arbitrary outputs. With exactly two outside the minimum total is 26. | Two 960-equation sharpness witnesses, independent pair cost histograms and orbit counts, and all 253,766 and 480,446 same-syndrome triples. The search and independent audit run in about 6 s together. [Proof and replay](OUTSIDE_PAIRS.md) |
| **C** | The two cubic CRT multipliers in the standard seven-term layout jointly require twelve general products. | Incidence constraints from all 49 units, all possible first-pure forms, and the 12-term upper construction. This numerical result already follows from Wang's cyclic result. [Proof](RESIDUALS.md#the-two-cubic-fields-together) |

The fixed seven-term residual and five-pairing checks take about 9 seconds, the four-shared coverage and independent component replay take about 3 minutes, and the symmetric eight-term section check takes about 12 seconds on the research host. All three commands are in [the reproduction instructions](RESIDUALS.md#reproduction).

The new 21-slot restrictions apply to arbitrary left multisets with the
stated incidences and to independently chosen right factors.
[Definitions, counts and witnesses](PROFILE_CUTS.md)

## Lean kernel checks

`Correctness.lean` reads `nist6.txt`, `nist7.txt`, and `nist8.txt` and proves
all-input correctness from the coefficient identities. The file also checks
the product counts. The three `bound` theorems in `Recurrences.lean` use the
actual saved `.xor` schedules and the minimum gate count defined in
`BlockCircuit.lean`. `transfer` gives the explicit construction with any
correct child circuit. ReducedRecurrences.lean checks the replacement output masks against each original schedule. JetRecurrence.lean checks the second eight-way decomposition and its overlap directly from the XOR circuits. The two additional modules compiled in about 20–30 seconds each. The project uses Lean's bundled standard library.

The relevant `#print axioms` output is:

```text
'PolyCircuit.P6.reduced_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P6.reduced_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P7.reduced_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P7.reduced_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P8.reduced_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P8.reduced_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.Jet8.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.Jet8.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankExchange.ResidualSeven.no_seven' depends on axioms: [propext, Quot.sound]
'PolyMul.correct_of_coefficients' depends on axioms: [propext, Quot.sound]
'PolyMul.nist6_product_count' does not depend on any axioms
'PolyMul.nist7_product_count' does not depend on any axioms
'PolyMul.nist8_product_count' does not depend on any axioms
'PolyMul.nist6_correct' depends on axioms: [propext, Quot.sound]
'PolyMul.nist7_correct' depends on axioms: [propext, Quot.sound]
'PolyMul.nist8_correct' depends on axioms: [propext, Quot.sound]
'PolyCircuit.P6.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P7.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P8.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P6.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P7.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolyCircuit.P8.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rank6Last.orientation0_checked' depends on axioms: [propext]
'Rank6Last.orientation1_checked' depends on axioms: [propext]
'Rank6Last.no_coefficient' depends on axioms: [propext, Quot.sound]
'Rank6Last.allowed_of_tight' depends on axioms: [propext, Quot.sound]
'RankExchange.exchange_many' depends on axioms: [propext, Quot.sound]
'RankExchange.six_normalize' depends on axioms: [propext, Quot.sound]
'RankExchange.rectangular_normalize' depends on axioms: [propext, Quot.sound]
'RankExchange.seven_normalize' depends on axioms: [propext, Quot.sound]
'RankExchange.eight_normalize' depends on axioms: [propext, Quot.sound]
'RankExchange.eight_to_seven' depends on axioms: [propext, Quot.sound]
'RankExchange.eight_excludes_22' depends on axioms: [propext, Quot.sound]
'RankExchange.MarkedRestriction.active_length' depends on axioms: [propext, Quot.sound]
'RankExchange.MarkedRestriction.marked_local_cover' depends on axioms: [propext, Quot.sound]
'RankExchange.MarkedRestriction.separator' depends on axioms: [propext]
```

All finite Lean checks use kernel evaluation. The suite uses pinned Lean and builds
its local modules in a temporary directory and checks the printed axioms.
The recurrence module checks took about 100 s in a mixed-load Linux run. The two rank-6 orientations and their coefficient lemma took 33 s.

## Computation and certificates

Times are observed wall times on x86-64 Linux. Commands in this table run
from `research/poly8`. The suite sets up the pinned solver and checker and
prints its own elapsed times.

| Level | Claim or finite coverage check | Reproduce | Observed time |
| --- | --- | --- | ---: |
| C | One two-domain rule excludes 20,979,505,520,122,030,063 normalized length-21 left multisets. The 45 saved rows cover the sixteen source profiles with two to four rows each. Both escaping profiles below admit no joint right completion. | `python3 -B verify_profile_cuts.py /tmp/p7-span` after compiling `rank_span.cpp`. The pinned suite also regenerates and checks the 20-comparison DRAT for the repeated profile. [Certificates](PROFILE_CUTS.md) | about 1 min for 6,442 local exclusions, under 1 s for DRAT |
| C | Eleven certified local restrictions on the repeated profile admit at most 19 of 20 input comparisons at once. Each of the 20 possible single omissions can be attained. | `python3 -B verify_input_comparisons.py` directly enumerates 11,319 maximal-pattern combinations. [Interpretation](PROFILE_CUTS.md#a-common-right-choice-for-all-coefficient-tests) | under 1 s |
| C | Two normalized, independent 21-slot lists, one with a repeated left form, meet every one-marked-product test on every left domain of dimension at most three. Both left profiles meet the previous proper-space capacities. The repeated-profile assignment also meets all 16,129 nonzero input-pair tests simultaneously. | `python3 -B verify_local_escapes.py` and the `--check-escape-capacities` option of the integrated seven-term sums verifier. [Coverage and quantifiers](PROFILE_CUTS.md#two-profiles-escape-every-one-slot-check-through-dimension-three) | about 2 s for local covers, capacity check included in rank suite |
| C | At each width 3–8, adjoining one asymmetric product to the Hankel space gives a rank-one-generated subspace of dimension 5 for 18 ordered pairs and dimension 6 for six ordered pairs. Every other asymmetric pair gives dimension 4. | `python3 -B verify_marked_classes.py`. Anti-diagonal differences and Gaussian elimination independently identify the quotient classes. [Definitions and exceptional pairs](RANK.md#all-single-asymmetric-products-at-widths-three-through-eight) | under 1 s |
| C | All 67 rectangular and 1,172 supplementary quotient exclusions also pass an independent Python enumeration using the weights of the original cosets. | `python3 -B verify_rank7_flats.py`. Direct enumeration checks 27 two-term controls. | 187 s |
| C | Each of the sixteen listed left profiles at length 21 is infeasible even with arbitrary right forms and outputs. | `python3 -B verify_rank7_marked.py /tmp/poly7-profile-span` after compiling `rank_span.cpp`. The 2,032 tests cover every partner for a marked slot, with 27 two-term controls and three 22-slot controls. [Construction and scope](RANK.md#one-marked-product-with-arbitrary-right-factors) | about 20 s |
| C | All 1,536 oriented pairs of the sixteen listed seven-term profiles at length 21 fail a three-dimensional span test, allowing every slot pairing. | `python3 -B verify_rank7_pairs.py /tmp/poly7-profile-span` after compiling `rank_span.cpp`. [Scope and controls](RANK.md#fixed-profile-pairs-at-21-products) | 14 s |
| C | The six-term Wang table covers 2,825 subspaces, with all 547 orbit proofs valid and rank at least 16 for the unrestricted tensor. An increased base-case claim is rejected. | `python3 -B verify_wang_p6.py proofs/wang/cert_full_q02_n06.pb.txt proofs/wang/cert_full_q02_n06.btp --self-test` | 1.2 s |
| C | The four anchor-duplicate counts exhaust rank16 profiles, with counts 3,042, 102, 5, 0. The output-space filter and two remaining orientations independently exclude rank16. | `g++ -std=c++20 -O3 -march=native verify_profiles.cpp -o /tmp/check-poly6 && python3 -B verify_rank6.py /tmp/check-poly6` | 27 s for the check |
| C | Evaluation anchors, the rank-preserving action, and the local wedge catalogue satisfy the finite normalization checks. | `python3 -B minimum_word_cases.py 6 && python3 -B verify_normalization.py` | about 1 s |
| C | Five-term full multiplication has rank13. The residual-code normalization covers 65,536 lifts, all excluded, and the 13-product certificate passes 225 equations. | `python3 -B verify_rank5.py && python3 -B verify.py --self-test fixtures/p5-r13.txt` | under 1 s |
| C | Independently verify 396, 637, and 960 scalar identities for the respective NIST schemes. A one-bit change is rejected in each. | `python3 -B verify.py --self-test nist6.txt nist7.txt nist8.txt` | under 1 s |
| C | In the eight-term symmetric CRT candidate family, the 12 mixed pools with a low-degree place and the unmixed pool cannot use 25 terms. The six-term calibration pool has optimum 18. | The CRT proof loop in `verify_all.sh` regenerates 12 DRATs, checks the unmixed proof, and rechecks the six-term 17/18 pair. [Recipe](CRT_SAT.md#証明の再検査) | included in the 28 s SAT group |
| C | For the other three mixed eight-term CRT pools, every quotient basis in the specified budget was checked. The independent counts are 6,997,132, 487,028, and 487,028. | `g++ -std=c++20 -O3 verify_rank_span.cpp -o /tmp/check-span && python3 -B rank_span_cases.py crt 8 25 \| /tmp/check-span` | a few seconds |
| C | The 8-term fixed $R,E$ have XOR complexity at least39 and75, respectively. They are achieved with 51 and85 XORs here. | `linear_exact_sat.py` and drat-trim check transpose budgets27 and38 in `verify_all.sh`. [Transposition argument](LINEAR.md#sat-による固定行列のゲート下界) | included in the 28 s SAT group |
| C | With three improved recurrences and the same catalogued inputs, 305 of 512 sizes improve versus the matched baseline. Of 107 sizes with comparison data, 61 improve over both the table and that baseline. | `python3 -B gate_bounds.py --output /tmp/gates.csv && cmp /tmp/gates.csv gates_to_512.csv` | under 1 s |
| C | The individual 96/128 circuits have their stated counts and coefficients. | `python3 -B verify_published_blocks.py /path/to/BinPolMult.tar.gz`, with the checker’s archive SHA-256. | under 1 s |
| C | From the six-term result, one obtains the lower bounds 18 for 6×7 and 19 for 7×7. The restriction transfer improves 594 entries of Wang's 7-term table. | `python3 -B transfer_rank_bounds.py`; use `--wang-p7` with the pinned comparison data to reproduce the count. [Transfer argument and data](RANK.md#transfer-to-seven-term-restrictions) | under 3 s |
| C | The previously listed 6-, 7-, and 8-term seeds exclude improvements with at most two external quotient directions. | The final span checks in `verify_all.sh`. [Scope and arguments](METHOD.md) | several minutes |

The SAT proofs certify their exact CNFs. Coverage for the whole six-term
rank calculation comes from the separate finite subspace and coefficient
checkers. The current general rank intervals at seven and eight terms are 21–22 and 23–26, respectively. The eight-term lower bound follows by the two-place restriction applied to the verified seven-term lower bound.

## Prose lemmas

The identification of a minimum bilinear decomposition with a rank-one
matrix span and the abstract tight-output argument are given in
[RANK.md](RANK.md). These interfaces have **P** level. The profile and
coefficient calculations that use them have finite checkers. The
simultaneous basis exchange and the eight-to-seven restriction now have
separate **L** statements in the packed binary matrix model.

The transposition argument for the $R,E$ XOR lower bounds and the
recurrence-catalogue rules are explained in [LINEAR.md](LINEAR.md). The
two concrete improvements at 96 and 128 have separate circuit-level
checks. Exact optimality of the other XOR schedules remains open.

## Dependencies and publication units

- Lean **4.19.0**, commit
  `6caaee842e9495688c1567e78c0e68dbb96942aa`, and its bundled standard
  library are Apache-2.0. `lean-toolchain` and the release archive
  SHA-256 are pinned.
- The proof suite pins PySAT **1.8.dev24** and six **1.17.0**. PySAT and
  six are MIT-licensed. Bundled solvers retain their respective
  upstream notices. The CI interpreter is Python **3.12.14**.
  [PySAT license](https://pypi.org/project/python-sat/1.8.dev24/)
- The independent DRAT verifier is drat-trim at
  `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` under its MIT license.
  The command pins its source hash and builds it.
  [License](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/LICENSE)
- Wang's certificate data are pinned to
  `9db3d215267932ba3e8801a10655a2d538ed13d8`. Their MIT notice is included,
  and the local Python checker replays the lower bounds without building
  Wang's C++ implementation. [License](proofs/wang/LICENSE)
- The independent concrete gate check fetches the external Yale circuit
  archive by its SHA-256 and reads two data files. The archive is not
  redistributed. [Author archive](https://www.cs.yale.edu/homes/peralta/CircuitStuff/BinPolMult.tar.gz)

The XOR artifact can stand on its own with the Lean modules, gate schedules,
checker, gate comparison data, and source citations. The rank-17 result is a
separate citable unit using the 17-term witness, capacity certificate,
included Wang data, and independent checkers. A third citable unit is the
seven-term lower bound with the rectangular certificate, pair-sum checker,
and the Lean transfer to eight terms. Each unit can be tagged for
archival after the intended metadata and archive contents receive a human
review. Allow roughly 30–60 minutes for that review and archive setup per
unit. A DOI and archival release are publication steps.
