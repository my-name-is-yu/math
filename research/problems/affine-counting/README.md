# How many assignments satisfy affine constraints on ternary choices?

Each site has labels 00, 10 and 01. Given arbitrary binary affine constraints across n sites, the number of solutions can be computed in deterministic O*(φⁿ) time, where φ is the golden ratio. The reduction expands signed two-point supports and evaluates a quadratic Gauss sum at each leaf.

Compare the output-sensitive enumeration bound in [Li, §6](https://arxiv.org/abs/2609.11982).

## Mathematical notes

- [Encoding ternary choices as binary choices](proof.md)

## Verification

Run these commands from this directory.

```sh
python3 checks/explore3-code.py
python3 checks/explore4-flats.py
python3 checks/explore4-cover.py
```
