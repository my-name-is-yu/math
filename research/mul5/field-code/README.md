# Five quadratic outputs and the binary code bound

For any five-output quadratic map, suppose each of its 31 nonzero scalar components needs at least five affine products. Then the map needs at least **13** affine products. The Lean proof extracts the binary readout code from an actual circuit and proves there is no binary linear code of length 12, dimension 5 and distance at least 5. The number of input variables is arbitrary. [Kernel statements](CLAIMS.md)

For multiplication modulo \(t^5+t^2+1\), every scalar component meets the hypothesis. Every circuit for the full five-term polynomial product also supplies the five field outputs. Both maps have quadratic multiplicative complexity exactly 13. The lower bounds cover all circuits in which the wires have degree at most two, including products that use previous gates. The enclosed 13-gate coefficient table verifies the upper bounds on all 1,024 inputs. [Physical lower bounds](FieldEnd.lean) · [Construction](../certificates/mul5_13.json)

For an unrestricted circuit computing the polynomial product, let \(k\) be its size and let \(b\) count its ANDs with two quadratic operands and a higher-degree output. If its nonzero higher-degree parts all agree modulo quadratic functions, **\(k+b\ge15\)**. In particular, the rank-one 11-gate branch needs at least four such gates, and the 12-gate branch needs at least three. The complete cost of unrestricted Mul₅ remains open in this artifact. [General transfer bound](../rank-one-budget/README.md)

## Reproduce

With Bash, Python 3.10+ and Lean 4.35.0-rc3 installed, run from the repository root:

```sh
./research/mul5/field-code/verify.sh
```

The command needs no network and uses the semantic library and quantitative transfer proof in the sibling rank-one package. Python emits small candidate lists. Lean proves that each list contains exactly the possible one-row extensions, proves that arbitrary columns can be put in the enumerated form, and verifies every nonzero polar direction of each field component. Separately, a Python verifier enumerates systematic row tails in a different order and evaluates the coefficient tables. [Normalization](Matrix.lean) · [Exhaustive search and coverage proof](Bridge.lean) · [Independent Python replay](../verify_field32_code.py)

## Relation to earlier results

The output-code principle for quadratic circuits appears in Boyar and Find. This artifact checks its specific length-12 obstruction and its connection to a semantic circuit model. Morse proves the quadratic 13-gate bound for Mul₅ via geometric capacity and gives the 13-product construction used here. The independent lower proof uses the field projection and binary codes, and has no dependency on Morse's Lean files or Mathlib. The rank-one consequence uses the separately checked transfer bound. Mirwald and Schnorr's two-output theorem is used elsewhere for unrestricted terminal columns and is not a premise of these kernel proofs. The repository was developed with AI assistance and has not received human peer review. [Boyar–Find](https://doi.org/10.1016/j.tcs.2018.02.023) · [Morse at the fixed version](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe) · [Rank-one package](https://github.com/my-name-is-yu/math/tree/2d27f333f636910da615b771a5e4f67aeec09e5b/research/mul5/rank-one-budget) · [Original construction license](../LICENSE-MORSE) · [License](../LICENSE) · [Citation](../../../CITATION.cff)
