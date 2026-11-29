# Claims and evidence

**C** is an exact finite certificate checked independently of circuit synthesis. **L** is a Lean kernel-checked declaration. Run `./research/mul5/four-output-gap/verify.sh` from the repository root. All claims concern Boolean XOR–AND circuits with free affine functions. A quadratic circuit may feed a previous quadratic gate into another gate, provided that all intermediate degrees stay at most two.

| Claim | Level | Evidence |
|---|---|---|
| On six inputs, the four quadratic outputs $(P,Q,R,T+u)$ have unrestricted complexity six and quadratic complexity seven. | C | `python3 -B research/mul5/four-output-gap/verify.py`, about 1 s. Both circuits on all 64 inputs, all light quadratics, all one-direction extensions and 698,027 quotient planes. The general lower bound uses the four independent targets, absence of internal affine products and the dimension cost of a high gate. |
| The explicit six- and seven-product circuits compute those homogeneous forms and the six-gate circuit has one nonzero high direction. | L, C | In `Witness.lean`, `FourOutputGap.both_compute` and `FourOutputGap.same_nonzero_high` check the literal functions over all 64 assignments and the high ANF coefficients. The Python checker verifies the wiring, budgets and coefficients separately. |
| Keeping $P,Q$ and correcting each return by the remaining core direction gives four cases. Only the correction $(0,u)$ yields a gap. The other three have exact cost six in both models. | C | Same four-output checker. The core dimension and all four choices are checked. The untwisted space belongs to the old five-output space. The separated member intersects it in dimension three. |
| On all 15 three-dimensional output projections of the separated member the exact costs agree. Three cost five and twelve cost six. | C | `python3 -B research/mul5/four-output-gap/verify_projections.py`, about 9 s. Upper witnesses, 12 input substitutions including the identity, 621 possible first-product classes and closed-space certificates for 34 checked orbits. |

Pinned Lean 4.35.0-rc3 printed:

```text
'FourOutputGap.both_compute' depends on axioms: [propext]
'FourOutputGap.same_nonzero_high' depends on axioms: [propext]
```

The exact lower bounds are C. Neither checker imports an upstream theorem. The earlier five-output coefficient words are used only for the intersection comparison. General three-output transfer remains outside the verified conclusions. [Proof and scope](README.md)
