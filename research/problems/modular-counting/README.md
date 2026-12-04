# How does precision affect the cost of computing a permanent or hafnian?

For standard residues modulo 2ᴷ, the direct permanent algorithm has an exponent of K/2+O(√K) in the matrix size N, with a prefactor depending on K. For the hafnian the independently checked bound is (K+2)^O(K) N^(⌊2(K−1)/3⌋+80) bit operations. Both algorithms are deterministic. A separate reduction recovers a partition function from one permanent residue.

Compare [Björklund, Husfeldt and Lyckberg](https://portal.research.lu.se/en/publications/computing-the-permanent-modulo-a-prime-power/) and [Hirai and Namba](https://arxiv.org/abs/1603.08073). The asymptotic coefficients alone do not determine the fastest algorithm at a fixed small K.

## Mathematical notes

- [Computing the integer hafnian modulo a power of two](hafnian.md)
- [Recovering a partition function with one query](one-query.md)
- [Layer expansions and width for the permanent](permanent.md)

- [Computing all coefficients for polynomial matrices](polynomial-input.md)
- [Expanding permutation signs over partial matchings](matching-sign.md)
- [Moment degree for bits of inversion statistics](comparison-moments.md)
- [The correction modulo eight and two four-point patterns](four-point-residue.md)

## Verification

Run these commands from this directory.

```sh
python3 checks/test_full.py
```

The polynomial input check requires NetworkX. Run python3 checks/run_e2e_literal.py 3 3 claim for the literal permanent expansion and python3 checks/k6_polynomial.py --check for the dense polynomial input cases.
