# Claim ledger

L denotes a Lean kernel declaration. C denotes a reproducible finite certificate with the stated interpretation. P denotes the written mathematical argument. Run `./research/mul5/seven-input-lifts/verify.sh` from the root (110 seconds locally). All checks in this directory run independently of upstream mathematical declarations.

| Claim | Level and evidence |
| --- | --- |
| For slope 283 the literal general and flat seven-AND expressions compute the indicated map. The two last general gates have quadratic sum and share a nonzero cubic coefficient. | L. `SevenInputLifts.circuits_correct`, `cancellation`, `nonzero_cubic`. |
| A radical certificate supplies a six-affine-product impossibility theorem for a three-output map on seven inputs. All eight exceptional target functions meet it, with unrestricted affine factor constants and free affine output corrections. | L. `SevenInputLifts.Radical.flat_lower_of_radicals`, `SevenInputLifts.Radical.no_six_flat_circuit`, `SevenInputLifts.Exceptional.no_six_flat`. `first_is_witness` identifies the first family member with the literal witness. See [the geometric argument](PROOF.md#a-geometric-lower-certificate-using-four-radicals). |
| All 262,144 slopes are covered in disjoint translation-shear classes of size 64. The 4,088 six-product upper circuits and the two seven-product circuits for each of eight exceptions compute their targets. | C. `python3 -B verify_lifts.py` in this directory checks all 128 inputs per table, all shear images and the nonlinear gates' full high parts. |
| A second verifier excludes all six-product flat circuits for the eight exceptional representatives on seven inputs. No triple of polar rank six admits five flat products. | C independently of the Lean lower bound. Same command. It enumerates the full coefficient profiles and all rank-six three-product decompositions needed, allowing arbitrary behavior on either slice. Semantic quadratic flattening uses the weight check. |
| For one high direction the early prefixes always admit a paid light representative. At a fourth-gate birth over three independent factor planes, every one of the 21,600 relevant stubborn collisions is affordable in one flat product. | C. `one_direction.cpp`, including every weight-threshold test and the pointwise fiber identities. |
| For two high directions the fresh-coordinate reductions are exhaustive at the level of input-linear parts. The 1,938 normalized rank-six returns at gate four have zero second rank-six returns at gate five. | C. `verify_normalization.py`, `two_directions.cpp`. A second implementation checks all seven coordinates on each supplied gate-four record using sparse Boolean ANF products and a linear solve for the second factor. `audit_fifth.cpp` uses the primary enumeration's gate-four manifest. |
| The resulting six-AND transfer yields the common exact costs 6 (261,632 slopes) and 7 (512 slopes). | Computer-assisted theorem. C checks above and the P circuit-to-case argument in [PROOF.md](PROOF.md). The whole transfer implication has no Lean declaration. |
| Every six-input triple is covered by the 144 terminal upper circuits. Each two-space flag has an extension of cost at most five. All slopes over seven further bases have six-product upper circuits. | C. `python3 -B verify_slices.py`. The 2,192 six-blade bases give a constructive cover via the twelve factor toggles. The checker replays the six-input flag actions by polar congruence. |
| A six-versus-more-than-six separation would require flat cost at most five on all 127 hyperplane directions. One essential triple has such restrictions and common cost six. | C for the constructive cover and the explicit boundary map, including all 127 restricted circuits and its full five-product exclusion. `python3 -B verify_light_slices.py`. The corollary uses the P transfer reduction on the exceptional base. |
| A two-high gate-five history survives when its second return may have rank four. A separate essential triple with six rank-six words and one rank-four word has cost six in both models. | C for both explicit histories, ranks, and five-column exclusion. `python3 -B verify_boundary.py`. The unrestricted five-gate reduction uses the same one-high argument (no nonzero target has rank two). |

The Lean version is 4.35.0-rc3, compiler commit `470d5ce1400764999581fd26d5d72b00d990b0f4`. The checked output is

```text
'SevenInputLifts.circuits_correct' depends on axioms: [propext]
'SevenInputLifts.cancellation' depends on axioms: [propext]
'SevenInputLifts.nonzero_cubic' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.Radical.flat_lower_of_radicals' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenInputLifts.Radical.no_six_flat_circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenInputLifts.Exceptional.first_is_witness' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.Exceptional.no_six_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The complete standalone run took 110.3 seconds locally, including compilation. The finite-only profile took about 32 seconds. The following are separate warm local measurements. The C++ timings exclude compilation.

| Verifier | Seconds |
| --- | ---: |
| `verify_normalization.py` | 0.42 |
| `one_direction.cpp` | 3.24 |
| `two_directions.cpp` | 5.30 |
| `audit_fifth.cpp` | 12.34 |
| `verify_lifts.py` | 1.18 |
| `verify_slices.py` | 1.62 |
| `verify_boundary.py` | 0.08 |
| `verify_light_slices.py` | 0.12 |


The P component covers the induction which simulates the symbolic high wire, the gate budget and the fresh-coordinate argument for circuits of arbitrary syntax. The finite checks certify the domain-specific cases consumed by this argument. A full Lean circuit semantics proof would need to connect those enumerations and the induction to the same typed circuit model. The claims concern three independent outputs and the specified rank and cost range.
