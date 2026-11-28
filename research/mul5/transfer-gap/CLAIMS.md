# Claim register

**L** denotes a Lean kernel check. **C** denotes an exact finite computation using a coefficient table and an independent checker. **P** denotes a written proof. Timings below were measured on the development Linux runner. The command to replay all L and C items is `./research/mul5/transfer-gap/verify.sh`.

| ID | Level | Claim | Reproduction and dependencies |
| --- | --- | --- | --- |
| G1 | L, C | The six sequential ANDs and the seven affine-input ANDs in the coefficient table both compute the same five quadratic forms. | `lean GapWitness.lean`, declarations `QuadraticTransferGap.six_computes` and `QuadraticTransferGap.seven_computes`. `python3 -B verify.py` independently checks all 64 inputs. |
| G2 | L, C | The six-AND circuit has high rank one, and all five quadratic target directions are independent. | `QuadraticTransferGap.high_projections` kernel-checks the common nonzero high part and the zero high parts of the first three gates. Target rank five is checked by `python3 -B verify.py`. |
| G3 | C | An all-quadratic circuit with at most six ANDs cannot compute this map. The dimensions of the 1,024 checked closed spaces, modulo affine functions, occur 641 times at dimension 3, 251 at dimension 4 and 132 at dimension 5. | `python3 -B verify.py`, approximately 17 s for G1–G3 together. The verifier enumerates all one-dimensional extensions, including those without a decomposable representative, and checks product closure in the semantic circuit model. |
| G4 | C | The exact unrestricted and all-quadratic complexities of the map are 6 and 7. | G1–G3, with the dimension argument in the README that any five-gate realization would be quadratic. |
| G5 | C | No six affine products span the five target forms modulo affine functions. | `python3 -B audit_affine_products.py`, approximately 0.2 s. This second checker verifies the affine-product model independently of G3. |
| G6 | P | The cross-block argument proves the affine-product obstruction directly and the Boolean fiber argument gives flattening for all-quadratic circuits. | [Written proof](PROOF.md). The alternative argument has no Lean translation here. G3 already checks the stronger semantic model directly. |

The Lean axioms printed by the pinned toolchain are

```text
'QuadraticTransferGap.six_computes' depends on axioms: [propext]
'QuadraticTransferGap.seven_computes' depends on axioms: [propext]
'QuadraticTransferGap.high_projections' depends on axioms: [propext]
```

None of these claims import Morse's Lean modules. The connection to the earlier literature uses its definitions and question, with no previous Mul₄ or Mul₅ lower bound as a premise.
