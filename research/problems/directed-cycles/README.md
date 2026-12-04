# How fast can we detect a directed Hamiltonian cycle?

For an n-vertex loopless simple digraph, the proposed algorithm decides existence in polynomial space and O*((√3)ⁿ) time. It has no false positives and false-negative probability at most 1/4. The weighted evaluation over a specified finite field of characteristic two is deterministic.

Compare [Koana and Kumabe](https://arxiv.org/abs/2609.39062) for general existence and [Li](https://arxiv.org/abs/2609.11982) for parity. For bounded outdegree, a [public sparse exact-counting theorem](https://github.com/xennygrimmato/math/blob/800a43a3c2ddab08e223f78912ff984e8afc09a1/lean-bridge-anthropic/bridge/EthFollowup/ExactHC/DirectedTheorems.lean) applies. The direct bounded-outdegree construction gives an explicit polynomial-space bound.

The [algebraic proof](weighted/Hamiltonicity.lean) and [resource bounds](resources/Resources.lean) use Lean 4.33.1. The resource model charges field arithmetic, enumeration and workspace.

## Mathematical notes

- [Low-precision cycle counting and coefficient extraction](low-bits.md)
- [Weighted sums of directed Hamiltonian cycles](proof.md)
- [Outdegree and cycle-count restrictions](restricted.md)

- [Sieving undirected cycles with a given independent set](independent-set.md)

## Verification

Run these commands from this directory. The Lean scripts use the adjacent [Lean 4.33.1 project](../proofs/README.md).

```sh
c++ -std=c++20 -O2 checks/h0_benchmark.cpp -o h0_benchmark
./h0_benchmark validate
./weighted/verify.sh
./resources/verify.sh
```
