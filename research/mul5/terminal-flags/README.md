# Last output columns of an eleven-AND Mul₅ circuit

The last AND of a circuit for the five-term polynomial product has nine binary output coefficients. A zero column can be removed. Two tests exclude **162 of the 511 nonzero columns**, conditional on the explicit unrestricted lower bounds below. Together the tests leave 349 possibilities. The high rank and internal gate history may be arbitrary. [Claims and verification levels](CLAIMS.md)

- **96 columns** are excluded using two-output transfer from Mirwald and Schnorr. Ninety are multiples of irreducible quintics. Six additional columns are excluded by comparing saturated polar ranks and the inverse alternating forms on their common image. Every required output-space flag is checked. [Two-form argument](../TERMINAL_PENCILS.md)
- **66 other columns** admit an eight-dimensional input restriction that drops the quadratic output dimension by two and retains all four outputs of GF(16) multiplication. This exclusion uses the computer-assisted general GF(16) lower bound nine, which includes a written schedule reduction. [Restriction argument](../FIELD_TERMINALS.md) · [Field dependency](../eight-input-lifts/CLAIMS.md)

There are two precise limits to further enumeration by these methods. All 174,251 eight-dimensional linear input sections were tested, which suffices for their affine translates. Exactly the 66 columns meet the joint rank-drop and field-recovery conditions. Separately, constructive upper bounds for every two-output subspace show that the stated output-flag recurrence alone cannot exclude more than the 96 columns, even if the true scalar and pair complexities are used at its leaves. The ceiling constrains this proof method. The general value of Mul₅ remains between 11 and 13. [Input sections](../FIELD16_SECTION_SCOPE.md) · [Flag ceiling](../OUTPUT_FLAG_LIMIT.md)

## Reproduce

Run with the pinned Lean 4.35.0-rc3 toolchain, Bash, Python 3.10+ and a C++20 compiler:

```sh
./research/mul5/terminal-flags/verify.sh
```

The command builds the output-flag theorem, checks its axiom manifest and replays the finite certificates. The numeric checks use no external datasets. The projection theorem imports the pinned code in the sibling eight-input package. The inputs and outputs are those of Morse's fixed five-term multiplication problem. The two-form and field assumptions are identified separately so a reader may replay the finite facts independently. AI assisted the research and independent reimplementations. The results have not been human peer reviewed. [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Morse](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe) · [License](../LICENSE) · [Citation](../../../CITATION.cff)
