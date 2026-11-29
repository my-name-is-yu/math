# Exact transfer for quadratic triples on seven inputs

**For every three-output quadratic Boolean map on seven inputs, the minimum number of AND gates agrees in unrestricted circuits, circuits with all wire values of degree at most two, and one layer of affine products.** The maximum is seven. Up to invertible input and output changes and free affine output terms, the unique seven-product three-space has coefficient words **920609, 18772, 4748**. All other triples admit at most six affine products. The global equality is a computer-assisted theorem with written circuit-to-case reductions. The independent semantic flattening theorem and the identification of the eight exceptional representatives are kernel checked. [Full proof](local-cover/PROOF.md) · [Claim levels and axioms](CLAIMS.md)

Given any three 21-bit coefficient words in lexicographic pair order, the constructor returns an optimal flat circuit and checks its outputs on all 128 inputs. Input masks use bits 0 through 6. Output masks may also select the gates in order from bit 7. Free affine terms of the requested map can be added to the readouts.

```sh
python3 -B research/mul5/seven-input-lifts/local-cover/synthesize.py 163885 1058023 196733
./research/mul5/seven-input-lifts/verify.sh
```

The first command returns six gates for the known boundary example. The second replays the certificates and Lean declarations with Lean 4.35.0-rc3. The 136 section charts cover 35,651,584 labeled slopes, including 5,582 changes of chart checked on the full cube. Every one of the 11,592 remaining five-gate terminal spaces has an explicit five-product circuit. In the 21-dimensional space of homogeneous quadratic coefficients, exactly 975,297,576,960 three-spaces on labeled inputs lie in the exceptional orbit.

Given the seven radical lines, three vector sums and one polar evaluation decide whether the full cost is seven. The reduction to one evaluation holds in every input dimension. For the exceptional representative the following command prints `7`. [Kernel proof](local-cover/RadicalFrame.lean)

```sh
python3 research/mul5/seven-input-lifts/local-cover/seven_product_test.py 920609 18772 4748
```

Even knowing all seven component radicals as subspaces in the original coordinates leaves the cost undecided. Two triples with precisely the same radicals have zero and two expensive hyperplane directions respectively. A second pair has the same radicals and the same eight expensive hyperplanes, yet its full costs are six and seven. The four full circuits and all 508 section circuits can be replayed independently. [Witnesses and polar evaluations](local-cover/PROOF.md#what-the-radical-data-determine)

## The constant-rank part of the proof

**For a three-output quadratic Boolean map on seven inputs, suppose that every nonzero output combination has polar rank six. If six unrestricted ANDs suffice, six products of affine inputs suffice.** This is a finite computer-assisted lower-bound transfer theorem. XORs and constants are free and unrestricted gates may reuse all previous AND outputs. A semantic quadratic circuit allows such reuse provided every wire has degree at most two. [Proof](PROOF.md) · [Verification levels](CLAIMS.md)

A fixed six-input map gives a case where the two slices are both optimally computable in six gates but the same budget cannot realize them jointly. Take homogeneous quadratic forms with coefficient words **16897, 692, 1356**, with bit positions given by the lexicographic pairs of six variables, starting at zero. For all triples of linear forms on six inputs, set $F_i(x,z)=q_i(x)+z\ell_i(x)$. Both $z=0$ and $z=1$ keep the same quadratic parts. On the seven-input domain every nonzero output combination still has polar rank six, since its restriction to $z=0$ already has rank six.

| Exact ANDs in both circuit models | Slopes | Classes under input shears |
| --- | ---: | ---: |
| 6 | 261,632 | 4,088 |
| 7 | 512 | 8 |

A shear $x\mapsto x+zb$ adds the three polar linear forms in direction $b$ to the slopes, up to free affine outputs. All 64 shears have distinct effects. The checker reconstructs all 262,144 labeled slopes from disjoint classes. The zero class is the only class with a redundant input direction. A common polar radical must project to the seventh coordinate since the base has a nonsingular component. A radical of the form $(b,1)$ forces the slope triple to be the shear of the zero slope. Thus **262,080** slopes have seven essential input directions.

## A concrete obstruction to extending the two slices

Use $\ell_1=x_0+x_1+x_3+x_4$, $\ell_2=x_2$, $\ell_3=0$. Its packed slope is 283. Both slices cost six, while the complete map costs seven in both models. Its unrestricted seven-gate witness ends in two different gates with the same nonzero cubic part. Their sum has degree at most two. Lean checks this sum, the nonzero cubic coefficient on $x_0x_1x_2$, and both the unrestricted and affine-product realizations on all 128 assignments. Lean also excludes every six-product affine circuit for all eight representatives by a polar-radical obstruction. An independent verifier reaches the same lower bound by enumerating three-product decompositions of rank-six output words. [Lean witness](Witness.lean) · [Lean lower bound](Exceptional.lean) · [Eight exceptional representatives](exceptions.jsonl)

The full list of exceptional packed slopes under the chosen shear normalization is 283, 837, 1251, 1725, 2228, 2794, 3404, 3858. The slope packs the three six-bit linear coefficient words in order from least significant to most significant. A gate pair contains two masks selecting XORs of input wires followed by earlier gate wires. The output masks use the same ordering. All 4,088 positive representative tables and both circuits for each exception are evaluated on all 128 inputs. [Six-product tables](upper.jsonl)

## Reproduce

From the repository root, with Bash, Python 3.10+, a C++20 compiler supporting 128-bit unsigned integers, and the Lean version in this directory, run

```sh
./research/mul5/seven-input-lifts/verify.sh
```

The same command with `--finite-only` runs every finite check. The complete check takes about three minutes with the compiler installed. Individual measurements and the axioms of each declaration are in [CLAIMS.md](CLAIMS.md). The package uses Lean's bundled Std and requires no other repository at runtime. CI installs the pinned Lean compiler and executes the same command.

## A necessary condition for a six-gate separation

**If a seven-input quadratic triple uses at most six general ANDs but more than six quadratic ANDs, all its six-dimensional affine hyperplanes have flat cost at most five.** Equivalently, if even one restriction has unrestricted optimum six, the full map has common optimum six or seven. A verifier covers the six-input slices using 1,328 flags. Seven of the eight possible hard bases accept **every** labeled slope with six products. The eighth is the exceptional family above. Slices with dependent outputs are included because every depth-two flag has an extension of flat cost at most five. This argument only uses upper circuits and explicit input changes from the six-input collection. [Slice proof](PROOF.md#when-an-optimal-six-input-slice-can-obstruct-transfer) · [Independent cover and lift verifier](verify_slices.py)

The necessary condition can occur. For the seven-input coefficient words **163885, 1058023, 196733** in lexicographic pair order, all 127 linear hyperplanes have supplied circuits of at most five products, and the full map has common optimum six. A general six-gate circuit with higher-degree cancellation agrees with the flat construction on all 128 inputs. The slice tables use four products on 11 hyperplanes and five on 116, with the same bounds for the parallel translates. These are upper bounds for the slices. [Literal certificates](all-slices-light.json) · [Full lower bound and slice verifier](verify_light_slices.py)

## Boundary of the constant-rank argument

Allowing one rank-four word changes a specific exclusion in the proof. An actual five-gate prefix with two independent high directions then returns two words of ranks six and four whose sum has rank six. Under the constant-rank-six hypothesis every such second return was excluded. A separate essential seven-input map with exactly one rank-four word has both an explicit nonlinear and a flat six-gate realization. Its other six words have rank six. This tests a failure of the proof condition and gives a case of transfer outside it. The full classification also covers these mixed-rank boundaries. [Boundary checker](verify_boundary.py) · [Mixed-rank circuit](mixed-rank.json)

## Relation to prior work

Mirwald and Schnorr treat scalar quadratic functions and pairs of quadratic functions. Boyar and Find relate bounds for quadratic circuits to binary codes and ask about optimality of quadratic circuits for vector-valued functions. We use coefficient codes to exclude flat circuits, then use the full Boolean wire histories to justify transferring this exclusion under the stated rank and gate bounds. Morse's four-term multiplication proof and five-term research led to the broader investigation. The checks here have no dependency on Morse's Lean declarations or on a value for five-term multiplication. The choice of base was informed by the earlier six-input certificate collection. The seven-input lower proof works directly from the displayed coefficients. [Mirwald–Schnorr (1992)](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find (2018)](https://doi.org/10.1016/j.tcs.2018.02.023) · [Morse, fixed revision](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe) · [Six-input certificate revision](https://github.com/my-name-is-yu/math/tree/619326009f4fabcc6330f9273a15c6d6087fd660/research/mul5/triple-transfer)

This software and its mathematical arguments were developed with AI assistance. They have not received human peer review. The independent computational review used a fresh AI session. [License](../LICENSE) · [Citation metadata](../../../CITATION.cff)
