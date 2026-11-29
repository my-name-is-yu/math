# A sharp upper bound for quadratic readouts of high-rank-one XOR–AND circuits

Count the ANDs whose **two actual operands have degree at most two and whose output has degree greater than two**. Call this count \(b\). If a circuit with \(k\) ANDs has nonzero high rank one, **one circuit of at most \(k+b-2\) affine products computes every quadratic output simultaneously**. The input count, output count and number of uses of higher-degree wires are arbitrary. XOR and constants are free. [Lean theorem and circuit model](RankOneBudget.lean) · [Claims and axiom output](CLAIMS.md)

In particular, \(b\le2\) allows a cost-preserving transfer, and \(b=1\) saves one product. The bound is sharp at \(b=3\). A six-input circuit has \(k=6\), three charged ANDs and five quadratic outputs whose optimal quadratic circuit needs seven products. The package checks the physical operands on all 64 inputs and certifies the lower bound over all 1,024 possible quadratic wire spaces. [Coefficient table](transfer-gap/certificate.json) · [Finite lower-bound verifier](transfer-gap/verify.py)

## Reproduce

With Python 3.10+ and Lean 4.35.0-rc3 installed, run from the repository root:

```sh
./research/mul5/rank-one-budget/verify.sh
```

The command builds the three Lean modules from source, compares every printed axiom list with the checked-in manifest, and replays the concrete witness. The verifier uses the bundled Lean standard library and the Python standard library. Its finite checks also run with `--finite-only`.

## Reading the theorem

Modulo the vector space of degree-at-most-two functions, the gate outputs span exactly one dimension. Over the binary field this means every pair of higher-degree outputs differs by a quadratic function. The first such output is a product \(H=UV\) of two available quadratic functions. The simulation retains \(H\) symbolically and builds a single flat circuit for the quadratic parts of all wires, including those needed later as operands.

For one subsequent product there are two estimates. If a factor contains the high class, the Boolean identity \(H^2=H\) reduces the new quadratic correction, up to available wires, to \((P+H)Y\). Sixteen representatives obtained by changing factor polarities have total weight at each input \(x\) equal to \(4+2Y(x)\). The function \(Y\) has a zero, since otherwise the corrected result would still carry the high class. Some representative therefore has weight strictly below \(3/8\) of the cube and costs at most one affine product. If two quadratic factors produce the high class again, the corresponding sixteen representatives have pointwise total six. Weight at most \(3/8\) costs at most two products. Both weight estimates and the chronological accounting are kernel-checked. [Weight proof](WeightBudget.lean) · [Simulation](RankOneBudget.lean)

The statistic counts semantic operand values in the chosen chronological computation. Different operand choices giving the same sequence of output functions may have different counts. A bound using only the number of high gate outputs follows because that number is at least \(b\). The theorem imposes no bound on higher-rank-two histories.

## Prior work and provenance

Mirwald and Schnorr prove transfer for one and two quadratic forms. Boyar and Find ask whether general and quadratic multiplicative complexity always coincide. The bound here concerns the high parts of the gates of a given unrestricted circuit. The inputs and outputs are unrestricted in number. Morse uses four-fiber weight identities for particular multiplication circuits. The proof here controls higher-degree feedback by an average over sixteen corrections and counts the gates of an arbitrary physical history. The artifact makes no claim of priority for the classical weight spectrum of quadratic Boolean functions. [Mirwald–Schnorr, 1992](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find, 2018](https://doi.org/10.1016/j.tcs.2018.02.023) · [Morse, fixed source](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe)

The MIT-licensed semantic circuit library is included from the seven-input package. The earlier six-input certificate and its closed-space verifier are included unchanged. The general bound and its Lean proof use no theorem about polynomial or field multiplication. An independent AI audit rebuilt the package and checked the charges by subset parity and second differences. The work was AI-assisted and has not received human peer review. [Semantic library at the fixed commit](https://github.com/my-name-is-yu/math/blob/a9ae3628b1e17d0aa4a355ff5af5df41668d85a4/research/mul5/seven-input-lifts/local-cover/Flatten.lean) · [Earlier witness](https://github.com/my-name-is-yu/math/tree/ef39d9a0c9869085e84c7a7bdbabaa87790b47cc/research/mul5/transfer-gap) · [License](../LICENSE) · [Citation](../../../CITATION.cff)
