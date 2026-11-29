#!/usr/bin/env python3
"""Check the finite cover of triples of six-variable quadratic forms and all upper circuits.

Children of a flag are the nonzero quotient vectors. Only explicit, invertible
substitutions are used. This checker does not require the full stabilizer groups
or the inequivalence of different terminal representatives. The unrestricted
lower bounds are independent truth-table certificates checked by lower.cpp.
"""
from collections import Counter, deque
from functools import cache
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(6), 2))
UNITS = (1, 2, 4, 8, 16, 32)
TRUTH = [sum(((x >> i & x >> j) & 1) << x for x in range(64)) for i, j in PAIRS]
INPUT = [sum(((x >> i) & 1) << x for x in range(64)) for i in range(6)]


def records(name):
    return [json.loads(line) for line in (HERE / name).read_text().splitlines()]


def sums(rows):
    result = [0]
    for row in rows:
        result.extend([x ^ row for x in result])
    return result


def select(mask, rows):
    assert 0 <= mask < 1 << len(rows)
    result = 0
    for i, x in enumerate(rows):
        if mask >> i & 1:
            result ^= x
    return result


def basis_shadows(table):
    # The squarefree degree-two coefficients follow from the four evaluations
    # at 0, e_i, e_j and e_i+e_j.
    return sum(((table ^ (table >> (1 << i)) ^ (table >> (1 << j)) ^
                 (table >> ((1 << i) | (1 << j)))) & 1) << k for k, (i, j) in enumerate(PAIRS))


@cache
def action(columns):
    assert len(columns) == 6 and set(sums(columns)) == set(range(64))
    image = sums(columns)
    rows = []
    for truth in TRUTH:
        table = sum(((truth >> pt) & 1) << x for x, pt in enumerate(image))
        shadow = basis_shadows(table)
        correction = table ^ select(shadow, TRUTH)
        assert correction in AFFINE
        rows.append(shadow)
    low, high = sums(rows[:8]), sums(rows[8:])
    return lambda q: low[q & 255] ^ high[q >> 8]


AFFINE = set(sums([*INPUT, (1 << 64) - 1]))


def inverse(cols):
    image = sums(cols)
    return tuple(image.index(i) for i in UNITS)


class Flag:
    def __init__(self, row):
        self.prefix = tuple(row["prefix"])
        sub = sums(self.prefix)
        assert len(set(sub)) == 1 << len(self.prefix)
        reduce = self.reduce = [min(q ^ v for v in sub) for q in range(1 << 15)]
        maps = [tuple(m) for m in row["maps"]]
        for m in maps:
            assert {action(m)(q) for q in sub} == set(sub)
        edges = [(action(m), action(inverse(m))) for m in maps]
        self.root = {}
        self.path = {}
        self.counts = Counter()
        for r in row["representatives"]:
            assert r and reduce[r] == r and r not in self.root
            self.root[r] = r
            todo = deque([r])
            while todo:
                q = todo.popleft()
                self.counts[r] += 1
                for forward, back in edges:
                    y = reduce[forward(q)]
                    if y in self.root:
                        assert self.root[y] == r
                        continue
                    assert reduce[back(y)] == q
                    self.root[y] = r
                    self.path[y] = (q, back)
                    todo.append(y)
        assert set(self.root) == set(reduce) - {0}

    def normalize(self, rows):
        current = self.reduce[rows[0]]
        rep = self.root[current]
        tail = rows[1:]
        while current != rep:
            current, back = self.path[current]
            tail = [back(q) for q in tail]
        return rep, tail


class Cover:
    def __init__(self):
        self.cost = {}
        for cert in records("circuits.jsonl"):
            target = tuple(cert["forms"])
            assert len(target) == 3 and len(set(sums(target))) == 8 and target not in self.cost
            wires = list(INPUT)
            for left, right in cert["gates"]:
                wires.append(select(left, INPUT) & select(right, INPUT))
            assert [select(mask, wires) for mask in cert["outputs"]] == [select(q, TRUTH) for q in target]
            self.cost[target] = len(cert["gates"])
        self.flags = {}
        for row in records("flags.jsonl"):
            f = Flag(row)
            assert f.prefix not in self.flags
            self.flags[f.prefix] = f
        weights = {(): 1}
        for depth in range(3):
            assert set(weights) == {p for p in self.flags if len(p) == depth}
            weights = {(*p, r): w * k for p, w in weights.items() for r, k in self.flags[p].counts.items()}
        self.terminal = {}
        counts = Counter()
        for item in records("changes.jsonl"):
            f, target = tuple(item["flag"]), tuple(item["target"])
            assert f in weights and f not in self.terminal and target in self.cost
            transform = action(tuple(item["inputs"]))
            assert {transform(q) for q in sums(f)} == set(sums(target))
            self.terminal[f] = target
            counts[self.cost[target]] += weights[f]
        assert set(weights) == set(self.terminal) and set(self.terminal.values()) == set(self.cost)
        assert all(k % 21 == 0 for k in counts.values())
        self.census = {c: k // 21 for c, k in sorted(counts.items())}
        assert sum(self.census.values()) == 32767 * 32766 * 32764 // (7 * 6 * 4)

    def lookup(self, rows):
        prefix = ()
        tail = list(rows)
        assert len(tail) == 3 and len(set(sums(tail))) == 8
        while tail:
            rep, tail = self.flags[prefix].normalize(tail)
            prefix = (*prefix, rep)
        return self.cost[self.terminal[prefix]]


def fixed_readouts(cover):
    gates = ((1, 10), (5, 8), (7, 9), (337, 224), (336, 232), (339, 228))
    wires = list(INPUT)
    for a, b in gates:
        wires.append(select(a, wires) & select(b, wires))
    quadratic = set()
    for table in sums(wires[6:]):
        q = basis_shadows(table)
        if table ^ select(q, TRUTH) in AFFINE:
            quadratic.add(q)
    fixed = [578, 513, 4693, 1827, 5]
    assert quadratic == set(sums(fixed)) and len(quadratic) == 32
    old = set(sums([1, 512, 579, 4631, 1889]))
    four = set(sums([578, 513, 4693, 1830]))
    triples = {}
    for t in combinations(sorted(quadratic - {0}), 3):
        space = frozenset(sums(t))
        if len(space) == 8:
            triples.setdefault(space, t)
    counts = Counter()
    for space, t in triples.items():
        counts[space <= old, space <= four, cover.lookup(t)] += 1
    unseen = {t for t in triples if not t <= old and not t <= four}
    for cert in records("new-readouts.jsonl"):
        target = [select(mask, fixed) for mask in cert["basis"]]
        unseen.remove(frozenset(sums(target)))
        wires = list(INPUT)
        for a, b in cert["gates"]:
            wires.append(select(a, INPUT) & select(b, INPUT))
        assert len(cert["gates"]) == cover.lookup(target)
        assert [select(m, wires) for m in cert["outputs"]] == [select(q, TRUTH) for q in target]
    assert not unseen
    assert counts == {(False, False, 3): 1, (False, False, 4): 18, (False, False, 5): 107,
                      (True, False, 5): 14, (False, True, 6): 12, (False, True, 5): 2,
                      (True, True, 5): 1}
    print("Fixed history: 155 triples; 126 newly covered; their optima are 3 (1), 4 (18), 5 (107).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    cover = Cover()
    print("Reachable flags:", len(cover.terminal), "certified targets:", len(cover.cost))
    print("Labeled target spaces by optimal AND count, conditional on lower.cpp:", cover.census)
    fixed_readouts(cover)
