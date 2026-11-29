"""List all inverse quotient planes with blade span of dimension eight.

Run via the four-translate checker. The target coordinate convention comes
from audit_affine_prefix, whose complement to the target uses lowest pivots.
"""
from itertools import combinations

from audit_affine_prefix import OUTPUTS, basis, reduce_mod, tabulate


def rank_eight_spaces():
    buckets = tabulate()
    base = basis(buckets[0])
    reps = {c: reduce_mod(values[0], base) for c, values in buckets.items() if c}
    internal = {
        c: basis(reduce_mod(x ^ values[0], base) for x in values[1:])
        for c, values in buckets.items() if c
    }
    active = [c for c, rows in internal.items() if rows]
    assert len(base) == 3 and len(active) == 43 and max(map(len, internal.values())) == 2

    def possible_planes():
        # To reach eight blades of independent rank at projected dimension two,
        # three independent kernel directions beyond base are needed. With two
        # active buckets, their pair finds the plane. With just one active
        # bucket, it must contribute two directions and all three bins must be
        # occupied, to supply the single transversal relation.
        for a, b in combinations(active, 2):
            c = a ^ b
            if internal.get(c) and c < max(a, b):
                continue
            yield a, b, c
        for a in active:
            if len(internal[a]) != 2:
                continue
            for b in reps:
                c = a ^ b
                if not internal[b] and b < c and c in reps and not internal[c]:
                    yield a, b, c

    def full(c, y):
        for i, word in enumerate(OUTPUTS):
            if y >> i & 1:
                c ^= word
        return c

    for a, b, c in possible_planes():
        extra = internal[a] + internal[b]
        if c in reps:
            extra = extra + internal[c] + [reps[a] ^ reps[b] ^ reps[c]]
        if len(basis(extra)) != 3:
            continue
        rows = basis(full(z, value) for z in (0, a, b, c) for value in buckets.get(z, ()))
        assert len(rows) == 8 and len(basis(rows + OUTPUTS)) == 11
        yield rows


if __name__ == "__main__":
    print("rank-eight spaces:", sum(1 for _ in rank_eight_spaces()))
