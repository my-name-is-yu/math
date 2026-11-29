# A six-input quadratic Boolean map with a one-AND transfer gap

This artifact specifies a quadratic map of six Boolean inputs and five outputs. Its unrestricted XOR–AND complexity is **6**. Its complexity when every intermediate wire has degree at most two is **7**. In the six-AND circuit, the nonquadratic wire parts span a one-dimensional space. XOR and constants are free, AND is binary, and an AND can use previous AND outputs. [Coefficient tables](certificate.json) · [Claims and verification levels](CLAIMS.md)

The example gives a negative answer to the universal transfer question stated by Boyar and Find. The first negative answer was published earlier by Y. Obuchi ([Obuchi 2026a](https://doi.org/10.5281/zenodo.24525440), 2026-11-25); this example was found independently and is not equivalent to it under linear substitution of the inputs. Their definition of a quadratic circuit is equivalent to requiring all gate values to have degree at most two. The finite obstruction in this artifact checks that semantic model directly, including ANDs whose factors use earlier quadratic outputs. Mirwald and Schnorr's positive results for one and two output forms apply to different output dimensions. [Boyar and Find, Definitions and Open Problems](https://doi.org/10.1016/j.tcs.2018.02.023) · [Author preprint](https://arxiv.org/abs/1407.6169v3) · [Mirwald and Schnorr, §§3–4](https://doi.org/10.1016/0304-3975(92)90235-8)

## Reproduce

From the repository root, install Python 3.10 or later and Lean 4.35.0-rc3. The Lean toolchain is pinned by commit and uses the standard library. With `elan`, the toolchain file selects the installed toolchain from the script's working directory.

```sh
./research/mul5/transfer-gap/verify.sh
```

Use `--python-only` to replay both finite checks with the Python standard library and no network. The runner enables Python assertions, which are part of the checking logic. The expected output includes 64 matching inputs, a high rank of one, and 1,024 quadratic wire ambients covered. The two verifiers use different Gaussian elimination or rank representations. [Exact claims](CLAIMS.md)

The bit masks in the coefficient table use bits 0–5 for inputs, bit 6 plus the zero-based AND index for each AND output, and the next bit for constant one. A coefficient row selects the XOR of its set bits. A target monomial is encoded by its set of variables, for example mask 33 means $x_0x_5$.

## How the lower bound is checked

Let $A$ be the space of affine functions and $T$ the five-dimensional space of homogeneous quadratic outputs. With at most six ANDs an all-quadratic circuit has final wire space $S$ containing $A+T$, with $\dim(S/A)\le 6$. There are 1,024 possible spaces $S$, including $A+T$ itself. For each, the checker constructs a space $W\subseteq S$ containing $A$, tests that every product of two members of $W$ that belongs to $S$ stays in $W$, and tests that $W$ misses part of $T$. Induction on the actual gate order rules out every such circuit. With at most five general ANDs the five independent output forms already fill the span of the gate outputs modulo $A$, forcing every gate to be quadratic. [Verifier](verify.py) · [Separate written lower proof](PROOF.md)

This example resolves the universal claim through one finite counterexample. It gives no new numerical value for Mul₅ and does not establish the least number of inputs or ANDs at which a gap can occur. The artifact was developed with AI assistance and has not undergone human peer review. It is distributed under the [MIT license](../LICENSE).
