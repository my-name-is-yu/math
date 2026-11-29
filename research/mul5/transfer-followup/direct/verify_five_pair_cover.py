"""Exact factor-pair cover for the five-output transfer-gap coefficient table."""
from itertools import combinations
import json
from pathlib import Path
import sys


def parity(word):
    return word.bit_count() & 1


def planes():
    # In each plane x < y < x+y uniquely chooses the two smallest directions.
    return [(x, y, x ^ y) for x, y in combinations(range(1, 64), 2)
            if y < (x ^ y)]


def wedge(x, y, pairs):
    return sum(((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << k
               for k, (i, j) in enumerate(pairs))


def main(certificate):
    data = json.loads(Path(certificate).read_text())
    assert data["inputs"] == 6
    pairs = list(combinations(range(6), 2))
    positions = {(1 << i) | (1 << j): k for k, (i, j) in enumerate(pairs)}
    span = [0]
    for row in data["target_monomials"]:
        assert len(row) == len(set(row)) and all(m in positions for m in row)
        form = sum(1 << positions[m] for m in row)
        span += [value ^ form for value in span]
    assert len(span) == len(set(span)) == 32
    flat_planes = planes()
    assert len(flat_planes) == 63 * 62 // 6
    atom = [wedge(a, b, pairs) for a, b, _ in flat_planes]
    assert len(set(atom)) == len(atom)
    # A plane is common isotropic iff all target polars vanish on its basis.
    isotropic = [(x, y) for (x, y, _), dual in zip(flat_planes, atom)
                 if all(not parity(dual & form) for form in span)]
    assert len(isotropic) == 43
    # On K=span(x,y), the restriction of s is a two-bit evaluation vector.
    # Record the nonzero vectors obtainable from each complete factor plane.
    restricted = []
    for x, y in isotropic:
        evaluate = [parity(s & x) | (parity(s & y) << 1) for s in range(64)]
        restricted.append([set(evaluate[s] for s in plane) - {0} for plane in flat_planes])
    labels = [min(a ^ f for f in span) for a in atom]
    indices = [i for i in range(len(atom)) if labels[i]]
    checked = 0
    for i, j in combinations(indices, 2):
        if labels[i] == labels[j]:
            continue
        checked += 1
        # In dimension two over F2, distinct nonzero vectors are independent.
        assert any(left and right and len(left | right) >= 2
                   for row in restricted for left, right in [(row[i], row[j])]), (i, j)
    print(f"{len(flat_planes)} planes, {len(isotropic)} common isotropic planes, "
          f"{len(indices)} non-target atoms, {checked} eligible pairs covered")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with Python assertions enabled")
    main(sys.argv[1] if len(sys.argv) == 2 else
         Path(__file__).resolve().parents[2] / "transfer-gap" / "certificate.json")
