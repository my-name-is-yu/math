# Five-output powers in the Boolean circuit model

`FiveBlock.quantitative_gap` concerns the five literal polynomials in [the single-block coefficient table](../../../transfer-gap/certificate.json). For every k it constructs a chronological unrestricted XOR–AND program of size 6k, proves that any semantic quadratic program producing the same readouts costs at least k more, and gives a 7k affine-product realization. Arbitrary gates may mix variables from different blocks. The separate unrestricted lower bound of 6k uses a written argument. [Unrestricted lower bound](../DIRECT-SUM.md)

The block variables of [the readouts](FiveBlockModel.lean) are elements of F₂. The chart in [SemanticFive](SemanticFive.lean) is a bijection to the recursive cube of 6k Boolean input bits. [SemanticChart](SemanticChart.lean) turns semantic gate and readout availability into membership of the actual function space modulo affines. The source [Flatten.lean](Flatten.lean) is the repository's [original all-arity proof](../../../rank-one-budget/vendor/Flatten.lean) with a redundant tactic at line 22 removed for Lean 4.19.0. [MatchedUpper](MatchedUpper.lean) connects the unrestricted construction and the lower bound to the same five functions on every assignment.

The [projection certificate](FiveGateSelection.lean) forces two selected product directions to be independent modulo five outputs of a single block. The [finite geometry](FiveBlockGeometry.lean) supplies a common isotropic plane and the [affine graph](AffineSlice.lean) kills these two products and the five outputs. [Compression](FlatCompression.lean) extracts surviving physical products and [the induction](FivePowerLower.lean) removes seven products per block. All finite reflection here is checked by the Lean kernel.

## Reproduce

Use Lean 4.19.0 as pinned by `lean-toolchain`. The Lake manifest pins mathlib and its transitive dependencies. The first command downloads compiled dependencies for a faster build. It can be omitted if they are already available locally.

```sh
cd research/mul5/transfer-followup/direct/kernel
lake exe cache get
./verify.sh
```

The script builds the declared modules, prints the logical axioms of the five reported theorems and checks them against the allowed kernel foundations. The physical circuit and its syntax are defined in [G5Blocks](G5Blocks.lean) and [PrivatePair](PrivatePair.lean). The standalone replay also checks these two files with Lean 4.35.0-rc3.
