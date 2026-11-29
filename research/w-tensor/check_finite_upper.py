"""Verify supplied upper decompositions over F3 and F4, entry by entry.

The table certifies the indicated upper bounds. Minimality where the bounds
match uses the general lower bounds proved in Lean.
"""

from itertools import product
from json import loads
from pathlib import Path


# Row and column order is 0, 1, u, u+1 with u^2 = u+1.
F4_TIMES = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def check_components(path):
    layout = {
        (3, "W2"): (6, 8), (3, "I2W2"): (8, 16), (3, "W3"): (9, 21),
        (4, "W2"): (6, 8), (4, "I2W2"): (8, 16), (4, "W3"): (9, 20),
    }
    table = loads(path.read_text())
    assert sorted((e["field"], e["target"]) for e in table) == sorted(layout)
    for entry in table:
        q, name, terms = entry["field"], entry["target"], entry["terms"]
        width, length = layout[q, name]
        assert len(terms) == length
        assert all(0 < c < q and len(vs) == width and
                   all(len(v) == 2 and any(v) and all(0 <= x < q for x in v) for v in vs)
                   for c, vs in terms)
        for bits in product(range(2), repeat=width):
            offset = 2 if name == "I2W2" else 0
            wanted = int((not offset or bits[0] == bits[1]) and all(
                sum(bits[j:j + 3]) == 1 for j in range(offset, width, 3)
            ))
            got = 0
            for scalar, factors in terms:
                for b, factor in zip(bits, factors):
                    scalar = (scalar * factor[b] % 3 if q == 3
                              else F4_TIMES[scalar][factor[b]])
                got = (got + scalar) % 3 if q == 3 else got ^ scalar
            assert got == wanted, (q, name, bits, got, wanted)
        print(f"F{q} {name}: {length} terms, {2**width} coefficients verified")


if __name__ == "__main__":
    check_components(Path(__file__).with_name("certificates") / "finite_upper.json")
