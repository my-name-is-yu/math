"""Read an independent rational coefficient table and verify the W upper bounds.

This checker reconstructs each separate-mode tensor from its listed terms.
It does not find a decomposition or certify minimality.
"""
from fractions import Fraction
from itertools import product
from json import loads
from math import prod
from pathlib import Path


def coefficient(target, bits):
    if target == "I2W2":
        if bits[0] != bits[1]:
            return 0
        bits = bits[2:]
    return int(all(sum(bits[i:i + 3]) == 1 for i in range(0, len(bits), 3)))


def verify(path):
    table = loads(path.read_text())
    expected_layout = {"W2": (6, 8), "I2W2": (8, 16), "W3": (9, 20)}
    assert sorted(entry["target"] for entry in table) == sorted(expected_layout)
    for entry in table:
        target = entry["target"]
        modes, length = expected_layout[target]
        terms = [(Fraction(weight), tuple(tuple(map(Fraction, v)) for v in factors))
                 for weight, factors in entry["terms"]]
        assert len(terms) == length
        assert all(w and len(v) == modes and all(len(x) == 2 and any(x) for x in v) for w, v in terms)
        for bits in product(range(2), repeat=modes):
            actual = sum(w * prod(x[b] for x, b in zip(v, bits)) for w, v in terms)
            assert actual == coefficient(target, bits), (target, bits, actual)
        print(f"{target}: {length} terms, all {2**modes} entries verified from the coefficient table")


if __name__ == "__main__":
    verify(Path(__file__).with_name("certificates") / "rational_upper.json")
