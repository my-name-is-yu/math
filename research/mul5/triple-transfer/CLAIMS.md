# Claims and verification levels

Run `./research/mul5/triple-transfer/verify.sh` from the repository root. The full replay took around 48 seconds locally. **L** denotes a Lean kernel check, **C** an independently replayable finite certificate and **P** a written consequence. The counting and lower-bound checkers use Python and C++ standard libraries. The Lean check uses the pinned standard library.

| Level | Claim | Evidence |
|---|---|---|
| C | Every independent quadratic triple on six inputs attains its unrestricted optimum using affine products. The 209,386,049,731 spaces have costs 3 through 6 with the distribution in the README. | Complete quotient-vector covers, explicit invertible input changes, actual upper circuits and 144 unrestricted truth-table lower certificates. |
| C | The flag coverage and terminal reductions preserve the output space up to an input change and free affine functions. | `verify_cover.py` checks every quotient vertex, orbit action and terminal map. The final flag count is divided by 21. |
| C | The previous six-gate sequence has a five-dimensional quadratic readout space modulo affine functions. Among the 126 newly covered triples, the exact optima are 3 (1), 4 (18), 5 (107). | All 64 gate combinations, direct circuit tables for the 126 triples and the six-input theorem. |
| L, C | The two coupled cancellation identities in the README hold for all eight Boolean inputs and six fixed coefficient bits. They give a six-product rewrite under any affine input substitution. | `TripleTransfer.two_direction_rewrite` and `verify_family.py`, all 64 parameter choices on 256 assignments. |
| C | The seven-input specialization has high rank two. Its 15 triples have equal optima in both models, four on two spaces and five on thirteen. | All 128 inputs per upper circuit, a checked six-input restriction per lower bound, and a direct common-radical check on the specified essential-arity-seven projection. |
| P | The six-input equality applies to triples of any arity whose common polar radical has codimension at most six. | Linear reduction and restriction to a section, given in the README. The arbitrary-arity coordinate argument has no separate kernel declaration in this package. |

Pinned Lean 4.35.0-rc3 printed:

```text
'TripleTransfer.two_direction_rewrite' does not depend on any axioms
```

The full unrestricted three-output problem beyond six essential directions is unresolved by these claims. [Proof and reproduction](README.md) · [License](../LICENSE) · [Citation metadata](../../../CITATION.cff)
