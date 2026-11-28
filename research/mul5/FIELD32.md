# A binary code certificate for the quadratic complexity of Mul₅

Both the five-coefficient polynomial product and multiplication in GF(32) have **flat and all-quadratic complexity exactly 13**. This supplies an independent lower bound for use with the rank-one transfer theorem. The unrestricted value for either map is a separate question. The argument is the classical output-code bound for quadratic circuits specialized to a five-dimensional nonsingular pencil. [Boyar–Find, Theorem 3](https://doi.org/10.1016/j.tcs.2018.02.023)

Use the field modulus \(t^5+t^2+1\). Reduction of the nine polynomial coefficients to the five field coefficients is linear, so a circuit for the polynomial product also supplies the field map. The checker verifies the same 13 affine products on all 1,024 inputs and verifies that all 31 scalar components of the field map have polar rank ten.

In any decomposition into at most twelve affine products, pad to twelve, and let each of the five outputs select a binary word of length twelve. A nonzero combination of the five outputs has rank ten. An affine product has alternating polar rank at most two, even when either factor mixes the two field operands. The weight of the corresponding word is therefore at least five. The five rows generate a binary linear code of dimension five and minimum distance at least five.

Every dimension-five code has five coordinates on which the restriction is invertible. Select these as the first five coordinates and row-reduce to the identity; the row space and all its weights are preserved. The remaining seven bits of the five rows must be distinct (two equal tails would give a word of weight two). Permute rows and their identity coordinates together to put the five tails in increasing order. The checker tests every extension of a partial systematic generator against every previously formed word. At depths zero through five it obtains 1, 64, 1,400, 10,920, 21,840 and 0. Thus no such code exists. Semantic flattening transfers the result to circuits in which all intermediate wire functions have degree at most two. [Kernel-checked flattening](rank-one-budget/vendor/Flatten.lean)

For a general circuit of nonzero high rank one with k gates, let b count gates with two quadratic factors and a higher-degree result. The kernel-checked bound gives \(13\le k+b-2\). A hypothetical 11-AND Mul₅ circuit with rank one must have at least **four** such gates; a 12-AND one must have at least **three**. No assumption on the number of later feedbacks is needed. The code obstruction and inputs are C, the general rank-one simulation is L. The information-set and polar arguments above connect the finite certificate to the circuit model. [Theorem](rank-one-budget/RankOneBudget.lean)

```sh
python3 -B research/mul5/verify_field32_code.py
```
