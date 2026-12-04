# What is the rank of the six-site hexacode tensor?

The binary tensor has ordinary rank 11 over the two-element field and border rank 8 over its algebraic closure. The witness has only 64 coefficients. The finite lower bound uses flattenings after deleting pure tensors and reducing the search by symmetry.

The base field is part of the ordinary-rank statement. The border upper bound uses a degeneration over an extension field.

The 11-term upper bound and the lower-bound orbit search use arithmetic in the binary field. The border-rank checker compares the eight-term degeneration in all 64 coordinates.

## Mathematical notes

- [六地点テンソルと退化](rank.md)

## Verification

Run these commands from this directory. The first command writes the orbit representatives used by the second.

```sh
python3 checks/b18_hex.py --deletions deletions.txt
python3 checks/b18_hex_rank.py deletions.txt
python3 checks/b18_hex_border.py
```
