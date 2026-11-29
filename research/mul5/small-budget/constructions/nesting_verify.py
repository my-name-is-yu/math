"""Check the nesting counts using only the original circuit coefficient tables."""
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path


MUL5 = Path(__file__).resolve().parents[2]
F = json.loads((MUL5 / "transfer-followup/circuits.json").read_text())["6"]["general"]
G = json.loads((MUL5 / "transfer-gap/certificate.json").read_text())["unrestricted"]


def xor_mask(mask, values):
    result = 0
    for i, value in enumerate(values):
        if (mask >> i) & 1:
            result ^= value
    return result


def evaluate(circuit, inputs):
    wires = list(inputs)
    for left, right in circuit["gates"]:
        wires.append(xor_mask(left, wires) & xor_mask(right, wires))
    return [xor_mask(mask, wires) for mask in circuit["outputs"]]


class Cube:
    def __init__(self, n):
        self.x = [sum(((point >> j) & 1) << point for point in range(1 << n))
                  for j in range(n)]
        self.one = (1 << (1 << n)) - 1
        self.pairs = [(i, j, self.x[i] & self.x[j])
                      for i, j in combinations(range(n), 2)]

    def residual(self, values):
        """Subtract the unique quadratic matching the values at weights 0, 1, 2."""
        if values & 1:
            values ^= self.one
        for i, linear in enumerate(self.x):
            if (values >> (1 << i)) & 1:
                values ^= linear
        for i, j, quadratic in self.pairs:
            if (values >> ((1 << i) | (1 << j))) & 1:
                values ^= quadratic
        return values


def polar_rank(circuit):
    x = Cube(6).x
    outs = evaluate(circuit, x)
    assert all(Cube(6).residual(output) == 0 for output in outs)
    equations = []
    for out in outs:
        def polar(i, j):
            a, b = 1 << i, 1 << j
            return (out ^ (out >> a) ^ (out >> b) ^ (out >> (a ^ b))) & 1

        for i, j in combinations(range(6), 2):
            left = sum(polar(k, j) << (6 * i + k) for k in range(6))
            right = sum(polar(i, k) << (6 * j + k) for k in range(6))
            equations.append(left ^ right)
    pivots = {}
    for row in equations:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    assert len(pivots) == 35
    return len(pivots)


def shared_chart(inner):
    cube = Cube(6)
    inner_outputs = evaluate(inner, cube.x)
    linear = [xor_mask(mask, cube.x) for mask in range(64)]
    symbols = [[cube.residual(xor_mask(mask, inner_outputs) & v) for v in linear]
               for mask in range(1 << len(inner_outputs))]
    histogram = Counter()
    for i, j in product(range(len(symbols)), repeat=2):
        if (i, j) == (0, 0):
            continue
        lines = Counter()
        planes = Counter()
        for d, a in product(range(1, 64), repeat=2):
            if d == a or symbols[i][d] != symbols[j][a]:
                continue
            points = tuple(sorted((a, d, a ^ d)))
            lines.update(points)
            planes[points] += 1
        # Of the ordered pairs of candidate planes, two identical planes
        # are counted at three nonzero intersection points.
        total = sum(planes.values()) ** 2 - sum(n * n for n in lines.values())
        total += 2 * sum(n * n for n in planes.values())
        if total:
            assert max(i, j) < 1 << (len(inner_outputs) - 2)
            rank = int(bool(i)) + int(bool(j)) - int(i != 0 and i == j)
            histogram[rank, total] += 1
    return histogram


def seven_chart(inner, outer):
    cube = Cube(7)
    a, b, c, d, _, f, g = cube.x
    inner_outputs = evaluate(inner, cube.x[:6])
    masks = range(1 << len(inner_outputs))
    inner_sums = [xor_mask(mask, inner_outputs) for mask in masks]
    # The coefficient of g in each return forces the c and d corrections
    # to have zero quadratic part. All inner output rows are independent.
    assert all(inner_sums[i] != 0 for i in masks if i)
    count = Counter()
    for i, j in product(masks, repeat=2):
        first_four = [a ^ inner_sums[i], b ^ inner_sums[j], c, d]
        if any(cube.residual(v) for v in evaluate(outer, first_four + [g, f])[:-2]):
            continue
        for h, k in product(masks, repeat=2):
            outs = evaluate(outer, first_four + [g ^ inner_sums[h], f ^ inner_sums[k]])
            if any(cube.residual(out) for out in outs):
                continue
            assert i == j == 0 and max(h, k) < 1 << (len(inner_outputs) - 2)
            count[len({0, h, k, h ^ k}).bit_length() - 1] += 1
    return count


if __name__ == "__main__":
    for name, inner in (("F", F), ("G", G)):
        print(name, "self-adjoint equation rank", polar_rank(inner))
        histogram = shared_chart(inner)
        expected = {(2, 180): 6} if name == "F" else {
            (1, 20160): 9, (2, 36): 18, (2, 96): 18, (2, 180): 6,
        }
        assert histogram == expected
        print(name, "eight-input compatible charts", sorted(histogram.items()))
        for outer_name, outer in (("F", F), ("G", G)):
            count = seven_chart(inner, outer)
            assert count == ({0: 1, 2: 3} if name == "F" else {0: 1, 1: 3, 2: 12})
            print(name, "into", outer_name, "seven-input compatible charts", sorted(count.items()))
