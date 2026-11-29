# Eight-input quadratic triples and multiplication in GF(16)

**Every one of the 2,097,152 one-variable extensions of the fixed seven-input triple (920609, 18772, 4748) has a seven-product circuit.** The 140 coefficient tables and two independent verifiers cover every labeled slope. An arbitrary slope can be converted to a physical circuit with the command below. One example includes a pair of gates with 18 identical cubic monomials and a quadratic return.

**A dimension-independent transfer theorem is kernel-checked in Lean.** If each AND introduces two fresh independent input coordinates, every quadratic readout is available in a single flat circuit with the same number of gates. Earlier gate values may be nonlinear and the number of outputs is arbitrary. Another kernel-checked criterion characterizes one-variable extensions at fixed flat cost. [Theorems and axiom reports](CLAIMS.md)

There is a computer-assisted transfer proof on eight inputs at budget seven for triples whose seven nonzero components all have polar rank eight. The resulting unrestricted costs for multiplication in GF(16) are eight ANDs for the three low bits and nine for the complete product. Both upper circuits are kernel-checked. The direct lower bound against seven affine products is finite and independently reproducible. The unrestricted lower bound also uses a written reduction from arbitrary gate schedules to the checked finite cases (P). [Proof and scope](PROOF.md)

## Reproduce

Run on Linux with Bash, Python 3.10+, a C++20 compiler supporting unsigned 128-bit integers, and Lean 4.35.0-rc3. The Lean compiler commit is checked, the only local Lean dependency is vendored, and a local replay needs no network. CI installs the pinned Lean release. All temporary binaries and proof objects are created outside the source tree.

```sh
./research/mul5/eight-input-lifts/verify.sh
```

Use `--finite-only` to run both finite implementations without Lean. To obtain an explicit eight-input circuit for a labeled slope, pack its three seven-bit linear coefficients into bits 0–6, 7–13 and 14–20, respectively.

```sh
python3 -B research/mul5/eight-input-lifts/construct.py 0x1fffff
```

Inputs occupy bits 0–7 and gate j occupies bit 8+j. Each mask selects an XOR by parity. Gates are listed in chronological order. The circuit constructor evaluates its result on every input before printing. [Coefficient format and checker](verify_lifts.py)

## Dependencies and limits

The fixed seven-input slice and the semantic flattening proof come from this repository's earlier release. Its semantic quadratic lower bound is Lean-checked. Its unrestricted lower bound includes a written schedule reduction, which remains P here. The eight-input finite-field example and the new kernel theorems are independent of that unrestricted lower bound. No result in this package imports a Morse theorem. [Pinned seven-input version](https://github.com/my-name-is-yu/math/tree/a9ae3628b1e17d0aa4a355ff5af5df41668d85a4/research/mul5/seven-input-lifts)

Mirwald and Schnorr treat one or two quadratic outputs. Boyar and Find formulate the general question and use output-column codes for quadratic circuits. Chudnovsky and Chudnovsky study bilinear finite-field multiplication. The lower bound here permits previous ANDs in either input of later gates, and the finite affine-product check allows factors mixing the two field operands. No claim of bibliographic priority is required by the certificates. [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find, author version](https://arxiv.org/abs/1407.6169v3) · [Chudnovsky–Chudnovsky](https://doi.org/10.1016/0885-064X(88)90012-X)

Three-output maps on eight inputs with other rank profiles and arbitrary larger budgets remain outside the constant-rank transfer theorem. The universal high-rank-one transfer claim already has a six-input counterexample with more outputs. The eight-input results supply no exact value of Mul₅. [Six-input counterexample](https://github.com/my-name-is-yu/math/tree/ef39d9a/research/mul5/transfer-gap)

This repository was developed with AI assistance, including independent AI reimplementation of the finite checks. It has not undergone human peer review. [Claims and verification levels](CLAIMS.md) · [MIT license](../LICENSE) · [Citation metadata](../../../CITATION.cff)
