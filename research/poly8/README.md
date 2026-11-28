# Binary polynomial multiplication over F₂

**The general bilinear rank at six terms is 17.** Two independent
enumerations cover every admissible input profile, and a single coefficient
excludes the two remaining left/right orientations. The saved 17-product
scheme supplies the upper bound. [Rank proof](RANK.md#exact-rank-17)

**The seven-term general rank is 21 or 22.** The 22-product construction
satisfies all 637 coefficient identities. For the lower bound, every
hypothetical 20-product basis would need 17 distinct non-evaluation forms
on each side. Their allowed pair sums rule out all such sets. The
six-by-seven rectangular product has general rank at least 19.
Restricting the eight-term product at two distinct evaluation points gives
**23–26** for its general rank. Lean checks the simultaneous inclusion of
the three evaluation products and the eight-to-seven restriction.
[Seven-term proof](RANK.md#excluding-twenty-products-by-pair-sums) ·
[Rectangular proof](RANK.md#six-by-seven-and-the-form-of-a-twenty-term-algorithm)

At the remaining budget of 21, two left-domain restrictions alone exclude
20,979,505,520,122,030,063 normalized multisets. Two explicit profiles pass
every single-slot test on all left domains through dimension three. Requiring
one common choice of right partners excludes both. The repeated profile
passes every nonzero input-pair test with the same assignment. Twenty
comparisons of input products suffice to exclude it once the local right
restrictions are used. [Rules, witnesses and DRAT](PROFILE_CUTS.md)

Any 21-product scheme must have at least five outputs spanning multiple
CRT places in each of nine coordinate frames. This condition allows arbitrary
left and right input factors. In the NIST scheme, replacing up to eight
complete triples cannot save a product. The unique critical eight-slot
residual has a Lean-checked obstruction. At eight terms, any symmetric
25-product scheme needs at least six outputs supported at multiple places
in each of seven CRT frames. For eight-term 25-product schemes with independent
inputs, at least four input products must lie outside the full local matrix
span in each of the six rank-26 CRT frames. With exactly two outside, the
minimum is 26 and a coefficient table attains it in each representative.
[CRT completions](OUTSIDE_PAIRS.md) · [Other restrictions](RESIDUALS.md)

For every positive block length $m$, the saved XOR circuits give these upper
bounds on the total number of two-input XOR and AND gates.

| Split | Bound |
| ---: | --- |
| 6 | $M(6m) \le 17M(m)+80m-25$ |
| 7 | $M(7m) \le 22M(m)+101m-29$ |
| 8 | $M(8m) \le 26M(m)+133m-36$ |

Lean checks the gate schedules, their coefficient identities, and the arbitrary
block-length circuit construction. Independent Python checks verify every
coefficient of the 6-, 7-, and 8-term decompositions. Two concrete composed
circuits use 6,942 gates at 96 terms and 11,166 gates at 128 terms.
Among 107 sizes with published numeric comparisons, the new catalogue beats
both the cited value and the matched baseline at 61.
[Claims and verification levels](CLAIMS.md) ·
[Gate counts through 512 terms](gates_to_512.csv)

## Reproduce

On Linux x86-64 with Bash, Python 3.12 with `venv`, a C/C++20 compiler, curl,
tar, zstd, and sha256sum, run from the repository root:

```sh
./research/poly8/verify_all.sh
```

The command fetches the pinned Lean release, Python packages, and
drat-trim source file. Lean builds with its bundled standard library. The 96- and 128-term
tests fetch the Find–Peralta circuit archive and verify its SHA-256. The workflow
uses the same command.
[Dependency and evidence details](CLAIMS.md) ·
[CI](../../.github/workflows/poly8-verify.yml)

## Sources and scope

The scalar coefficient matrices for six, seven, and eight terms come from
Çalık, Dworkin, Dykas, and Peralta (2019), §4. This artifact provides new XOR
schedules for the same linear maps and an alternative eight-way CRT coefficient table. It uses Find–Peralta's block recombination
and gate-count convention. Its gate table compares explicit source anchors
and a matched recurrence catalogue. The rank proof uses Wang’s restriction
bounds, which the included standard-library checker verifies from the
archived certificates. At eight terms the saved scheme uses 26 products.
[Source comparison](LITERATURE.md) ·
[Rank search scope](RANK.md) ·
[Experiment log](RESULTS.md)

AI was used to obtain and document these results. They have not undergone human
peer review. The proof artifacts and checks define the scope of the reported
results. [License](../../LICENSE) · [Citation metadata](../../CITATION.cff)
