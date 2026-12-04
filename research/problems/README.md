# Problems and proofs

Each entry states a question, the hypotheses of the result, and its evidence. AI assisted the derivations and verification code. These manuscripts have not undergone independent human peer review. A finite check establishes only the cases it enumerates. Each formal theorem has the hypotheses in its Lean declaration.

To reproduce a Lean result, start with the verification instructions in its entry. For example, the [determinantal size bound modulo four](matrix-representations/README.md#verification) gives the theorem name, hypotheses, and build command. The [Lean workflow](../../.github/workflows/problem-proofs.yml) runs the collection’s formal checks on request. The [automatic CI checks](../../verify-certificates) run selected finite computations on pushes to main and on pull requests.

- [Which forbidden permutations admit efficient weighted counting?](pattern-avoidance/README.md)
- [What is the rank of the six-site hexacode tensor?](hexacode/README.md)
- [How fast can we detect a directed Hamiltonian cycle?](directed-cycles/README.md)
- [Can a spanning tree have exactly the prescribed leaves?](spanning-trees/README.md)
- [How many assignments satisfy affine constraints on ternary choices?](affine-counting/README.md)
- [What changes when one coordinate of an odd fiber is fixed?](binary-fibers/README.md)
- [How does precision affect the cost of computing a permanent or hafnian?](modular-counting/README.md)
- [Where are the tractable points for inversion and cycle weights?](weighted-permutations/README.md)
- [How many determinants can replace a permanent?](matrix-representations/README.md)
- [Can low rank accelerate mixed discriminants in characteristic two?](mixed-discriminants/README.md)
- [Does counting clique parity stay hard with symmetric input tables?](clique-parity/README.md)
- [What can a bounded-occurrence exact counter compute?](csp-extension/README.md)
- [How many pure spinors represent three four-mode column states?](spinors/README.md)
- [What do rank and width constraints cost in an exact decomposition?](swap-and-width/README.md)
- [Finite counterexamples and restricted counting models](small-constructions/README.md)

The [two-pattern orbit count](pattern-avoidance/checks/count_pairs.py) and [Paley coloring enumeration](small-constructions/checks/k1r15_shift_probe.py) run with the Python standard library. For the hexacode, generate the orbit representatives before running the rank checker, as described in its entry.
