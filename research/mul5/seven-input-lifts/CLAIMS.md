# Claim ledger

L denotes a Lean kernel declaration. C denotes a reproducible finite certificate with the stated interpretation. P denotes the written mathematical argument. Run `./research/mul5/seven-input-lifts/verify.sh` from the root. All checks in this directory run independently of upstream mathematical declarations.

| Claim | Level and evidence |
| --- | --- |
| Every independent seven-input triple outside the unique exceptional orbit has a flat circuit of size at most six. The exception has a seven-product construction and no semantic quadratic circuit of size six. | C for the constructive cover, L for the explicit semantic lower bound. `local-cover/synthesize.py` emits a coefficient table for any given triple and checks all inputs. This positive six-product implication does not require unrestricted history reductions. |
| For every seven-input quadratic triple the general, all-quadratic and flat optima coincide. The maximum is seven in exactly one input/output equivalence class. | Computer-assisted theorem (C+P). Explicit constructive charts and bounded-history checks are C. The passage from arbitrary circuits to the schedules below and in the constant-rank proof is P. [Full proof](local-cover/PROOF.md) |
| All 35,651,584 labeled slopes over the 136 affordable charts are directly covered, transported to a covered chart, or transported to one of eight named exceptions. | C. `local-cover/verify_cover.py` with the two C++ verifiers compiled by the runner. An independent residual-rank computation reproduces all 338,816 labeled direct holes. Every chart change is checked on all 128 inputs. |
| An expensive section has one of 19 full radical signatures. The whole signature can agree for a pair with opposite local outcomes. | C. `python3 -B local-cover/verify_geometry.py`. It independently excludes five flat products on the eight candidate six-input bases. |
| In fixed coordinates two essential triples have identical radicals and zero versus two expensive hyperplane directions. A second pair has identical radicals and the same eight expensive directions but full flat costs six and seven. | L for equality of the radicals and the exceptional target, `RadicalTwins.same_radicals`, `RadicalTwins.seven_is_exception` (22.9 s). C for the section counts and circuits, `python3 -B local-cover/verify_twins.py` (0.9 s). All 508 section circuits have explicit readouts. The 18 changes to the earlier six-input lower certificates are checked. The lower bound of seven on the second pair uses the explicit exceptional theorem. |
| For a three-bit family of alternating forms in any input dimension, three vector equations on chosen radical vectors force the seven star evaluations to agree. On seven inputs this gives a six-flat-product exclusion from one polar bit when all seven radicals are lines. | L, `RadicalFrame.one_star_test`, `star_sums`, `no_six_from_one_bit` (0.9 s locally). The converse orbit criterion uses the constructive C cover. `local-cover/verify_exception.py` compares the fast test with all 4,096 representatives in the constant-rank chart. |
| Both normalized schedules with two high directions give 11,592 essential five-gate terminal spaces after the stated rank filters. All have five-product realizations. | C for the enumeration and the 128-point witnesses. `local-cover/five_histories.cpp` and `local-cover/verify_five.py`. The completeness proof for the schedules and rank filters is P. |
| The eight exceptional triples lie in one orbit even with the output basis fixed. Its stabilizer as a three-space has order 168, giving 975,297,576,960 labeled three-spaces. | Orbit equivalences L, `SevenInputLifts.Orbit.exceptional_one_orbit`. Stabilizer enumeration and an independent weighted fixed-section count C, `python3 -B local-cover/verify_exception.py`. The circuit classification uses the global cover. |
| In arbitrary input dimension, a semantic quadratic circuit of any size can be replaced by the same number of affine products. All eight explicit targets exclude semantic quadratic circuits of size at most six. | L, `SevenInputLifts.Semantic.flatten`, `lower_to_quadratic`, `SevenInputLifts.SemanticLower.no_six_semantic`. The latter ties the actual target functions, short circuits and readouts to the polar obstruction. [General proof](local-cover/Flatten.lean) · [Concrete bridge](local-cover/SemanticLower.lean) |
| A flat circuit on a section extends with one extra AND when the slopes span at most one direction modulo constants. Two independent components sharing the transverse radical direction suffice. | L in section coordinates, `SevenInputLifts.Semantic.extend_rank_one` and `extend_two_radicals`. The choice of adapted bases is linear algebra. [Proof](local-cover/Section.lean) |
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
'SevenInputLifts.Orbit.exceptional_one_orbit' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.Semantic.affine_product_quadratic' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.Semantic.small_support_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenInputLifts.Semantic.flatten' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenInputLifts.Semantic.lower_to_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenInputLifts.Semantic.extend_rank_one' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.Semantic.extend_two_radicals' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.SemanticLower.no_six_semantic' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenInputLifts.RadicalTwins.same_radicals' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.RadicalTwins.seven_is_exception' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.RadicalFrame.star_values_agree' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.RadicalFrame.star_sums' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.RadicalFrame.one_star_test' depends on axioms: [propext, Quot.sound]
'SevenInputLifts.RadicalFrame.no_six_from_one_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A full local replay including the semantic circuit bridge took **156.4 seconds**. Use the one-command runner for the complete certificate inputs and the pinned compiler. Representative warm measurements for the new checks are below; the C++ times exclude compilation.

| New check, relative to this package | Seconds |
|---|---:|
| `local-cover/verify_cover.py <cover_slopes> <audit_slopes>` | 3.00 |
| `local-cover/verify_geometry.py` | 1.82 |
| `local-cover/verify_exception.py`, including the second count and 4,096 orbit tests | 3.36 |
| `five_histories > manifest` | 18.81 |
| `local-cover/verify_five.py manifest` | 0.15 |
| `local-cover/verify_solver.py` | 0.41 |

The constant-rank portion alone previously took 110.3 seconds including compilation. The following are separate warm local measurements for that portion. The C++ timings exclude compilation.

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


The P component covers the induction which simulates the symbolic high wire, the gate budget and the fresh-coordinate argument for circuits of arbitrary syntax. The finite checks certify the domain-specific cases consumed by this argument. A full Lean circuit semantics proof would need to connect those enumerations and the induction to the same typed circuit model. The five-gate proof also uses the first-blade argument, the two possible high-birth schedules, and standard symplectic reduction. The extension to dependent triples is given in the full proof. The seven-input theorem makes no assertion about triples of higher essential arity.
