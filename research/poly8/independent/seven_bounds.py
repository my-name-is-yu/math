"""Replay the one-sided restriction lemmas and generate seven-term set constraints."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import argparse

PROOFS = Path(__file__).resolve().parents[1] / "proofs"


def bits(n):
    while n:
        low = n & -n
        yield low.bit_length() - 1
        n -= low


def elements(basis):
    result = [0]
    for row in basis:
        result += [x ^ row for x in result]
    return result


def space_key(rows):
    return sum(1 << x for x in elements(rows))


def eliminate(x, pivots):
    for p in pivots:
        x = min(x, x ^ p)
    return x


def echelon(rows):
    base = []
    for row in rows:
        rem = eliminate(row, base)
        if rem:
            base.append(rem)
            base.sort(reverse=True)
    return base


@cache
def local_spaces(d):
    """Every subspace once, by its reduced basis with leading low bits."""
    result = []
    for size in range(d + 1):
        for pivots in combinations(range(d), size):
            choices = [elements([1 << j for j in range(p + 1, d) if j not in pivots]) for p in pivots]
            for fills in product(*choices):
                basis = tuple(fill | (1 << p) for fill, p in zip(fills, pivots))
                annihilator = sum(1 << u for u in range(1, 1 << d)
                                  if all((u & row).bit_count() % 2 == 0 for row in basis))
                result.append((basis, annihilator))
    return result


def multiply(p, q):
    a = 0
    for j in bits(q):
        a ^= p << j
    return a


def change(x, width, translate):
    if not translate:
        return int(f"{x:0{width}b}"[::-1], 2)
    result = 0
    for i in bits(x):
        # Lucas' theorem: exactly the submasks j of i occur in (1+x)^i.
        result ^= sum(1 << j for j in range(i + 1) if j & i == j)
    return result


def actions():
    ident = tuple(range(128))
    generators = [tuple(change(x, 7, t) for x in ident) for t in (False, True)]
    for t, gen in zip((False, True), generators):
        assert set(gen) == set(ident)
        for i in range(7):
            for j in range(7):
                assert multiply(gen[1 << i], gen[1 << j]) == change(1 << (i + j), 13, t)
    group = {ident}
    todo = [ident]
    while todo:
        perm = todo.pop()
        for gen in generators:
            image = tuple(gen[p] for p in perm)
            if image not in group:
                group.add(image)
                todo.append(image)
    assert len(group) == 6
    return sorted(group)


def slices(basis):
    return [sum(((p >> (k - j)) & 1) << (7 * i + j)
                for i, p in enumerate(basis) for j in range(7) if j <= k)
            for k in range(13)]


def rank_one_left(matrix, d):
    assert 0 < matrix < 1 << (7 * d)
    rows = [(matrix >> (7 * i)) & 127 for i in range(d)]
    assert len(set(rows) - {0}) == 1
    return sum(1 << i for i, row in enumerate(rows) if row)


def all_anchors(h):
    """Choose independent rank-one matrices in H for a certificate without a list."""
    rows = []
    piv = []
    for m in elements(h):
        chunks = {(m >> i) & 127 for i in range(0, m.bit_length(), 7)} - {0}
        if len(chunks) != 1:
            continue
        rem = eliminate(m, piv)
        if rem:
            rows.append(m)
            piv = echelon([*piv, rem])
    return rows


def profile_exists(goal, slots, restrictions):
    """A slot is available once; choose any goal of them, with no repeated slot.

    Several slots may have the same form. Capacities are on the chosen slots,
    including different slots bearing the same label.
    """
    if goal == 0:
        return True
    if len(slots) < goal:
        return False
    mask_for = {}
    for i, u in enumerate(slots):
        mask_for[u] = mask_for.get(u, 0) | (1 << i)
    rules = []
    for forms, cap in restrictions:
        mask = sum(mask_for.get(u, 0) for u in bits(forms))
        if mask.bit_count() > cap:
            rules.append((mask, cap))
    # choosing the most constrained labels first need not agree with certificate order
    initial = (1 << len(slots)) - 1
    for mask, cap in rules:
        if cap == 0:
            initial &= ~mask
    rules = [(m, c) for m, c in rules if c and (m & initial).bit_count() > c]
    incident = [[(m, c) for m, c in rules if m >> i & 1] for i in range(len(slots))]

    def visit(need, chosen, available):
        if not need:
            return True
        while available.bit_count() >= need:
            bit = available & -available
            available ^= bit
            selected = chosen | bit
            future = available
            for mask, cap in incident[bit.bit_length() - 1]:
                if (mask & selected).bit_count() == cap:
                    future &= ~mask
            if visit(need - 1, selected, future):
                return True
        return False

    return visit(goal, 0, initial)


def prove_profile(basis, lower, anchors, bounds):
    points = elements(basis)
    d = len(basis)
    assert len(set(points)) == 1 << d
    h = echelon(slices(basis))
    if len(h) >= lower:
        return
    if anchors is None:
        anchors = all_anchors(h)
    assert len(echelon(anchors)) == len(anchors)
    assert all(eliminate(m, h) == 0 for m in anchors)
    forced = [rank_one_left(m, d) for m in anchors]
    budget = lower - 1
    assert budget <= 7 * d
    constraints = []
    copies = [budget] * (1 << d)
    for local_basis, annihilator in local_spaces(d):
        if not local_basis or not annihilator:
            continue
        key = space_key([points[i] for i in local_basis])
        residual = budget - bounds[key] - sum((annihilator >> u) & 1 for u in forced)
        if residual < 0:
            return
        constraints.append((annihilator, residual))
        if annihilator.bit_count() == 1:
            copies[annihilator.bit_length() - 1] = residual
    slots = [u for u in range(1, 1 << d) for _ in range(copies[u])]
    if profile_exists(budget - len(forced), slots, constraints):
        raise ValueError(f"unproved profile bound {lower} on {basis}")


def parse_data():
    rows = []
    for line in (PROOFS / "rank7-restrictions.txt").read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        rank, basis, anchors = line.split("|")
        rows.append((int(rank), [int(x, 16) for x in basis.split()], [int(x, 16) for x in anchors.split()]))
    extra = []
    for line in (PROOFS / "rank7-sum-restrictions.txt").read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        tags, basis = line.split("|")
        rule, rank = tags.split()
        assert rule in ("quotient", "profiles")
        extra.append((rule, int(rank), [int(x, 16) for x in basis.split()]))
    return rows, extra


def replay():
    group = actions()
    bounds = {}
    for b, _ in local_spaces(7):
        flatten = len(echelon(p << j for p in b for j in range(7)))
        # Every nonzero input has output-map rank seven. Every nonzero
        # left functional is active at exactly 2^(d-1) of those inputs.
        d = len(b)
        incidence = (7 * ((1 << d) - 1) + (1 << (d - 1)) - 1) // (1 << (d - 1)) if d else 0
        bounds[space_key(b)] = max(flatten, incidence)

    def install(rank, basis):
        for g in group:
            key = space_key([g[p] for p in basis])
            bounds[key] = max(rank, bounds[key])

    rows, extra = parse_data()
    for d in range(3, 8):
        selected = [r for r in rows if len(r[1]) == d]
        for rank, basis, anchors in selected:
            prove_profile(basis, rank, anchors, bounds)
            install(rank, basis)
        print(f"ordinary restriction rows, dimension {d}: {len(selected)}", flush=True)
    counts = {r: 0 for r in (18, 19)}
    for basis, annihilator in local_spaces(7):
        if len(basis) == 6:
            rank = bounds[space_key(basis)]
            counts[rank] += 1
            assert rank == (18 if annihilator.bit_length() - 1 in (1, 64, 127) else 19)
    print(f"hyperplane lower bounds: {counts}", flush=True)
    for rule, rank, basis in extra:
        if rule == "profiles":
            prove_profile(basis, rank, None, bounds)
        # 'quotient' is certified separately by the independent flat checker
        install(rank, basis)
    print("supplement:", {rule: sum(r == rule for r, *_ in extra) for rule in ("quotient", "profiles")}, flush=True)
    return bounds, group


def export(bounds, group, dest):
    anchors = (1 << 1) | (1 << 64) | (1 << 127)
    # Only cap<4 can forbid a subset of size at most four. Cap=3 on a
    # three-point plane cannot constrain four vertices.
    active = []
    for b, annihilator in local_spaces(7):
        capacity = 20 - bounds[space_key(b)] - (annihilator & anchors).bit_count()
        e = annihilator & ~anchors
        if capacity < 4 and capacity < e.bit_count():
            assert capacity >= 0
            active.append((capacity, e))
    with open(dest, "w") as out:
        print(len(active), file=out)
        for cap, e in active:
            print(cap, e >> 64, e % (1 << 64), file=out)
        print(len(group), file=out)
        for g in group:
            # Pull back linear forms along the primal permutation.
            dual = [sum((((g[1 << i] & v).bit_count() % 2) << i) for i in range(7)) for v in range(128)]
            assert {dual[1], dual[64], dual[127]} == {1, 64, 127}
            print(*dual, file=out)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run this checker with Python assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", help="input for the independent final set search")
    export(*replay(), cli.parse_args().output)
