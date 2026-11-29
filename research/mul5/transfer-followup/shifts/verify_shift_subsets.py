"""Verify the literal tables and the transformation cover for the additive one bound."""
import gzip
import json
from itertools import combinations
from pathlib import Path

from verify_shifts import anf, dimension, high_shadow, linear, parity, quadratic, require

def core_tables(p, q):
    return tuple(sum(((quadratic(f, 4) >> (x & 15)) & 1) << x
                     for x in range(64)) for f in (p, q))

def differences(p, q, d):
    p0, q0 = core_tables(p, q)
    p, q = p0 ^ linear(16, 6), q0 ^ linear(32, 6)
    result = {}
    for ell in range(1 << d):
        for m in range(1 << d):
            target = (p & q) ^ ((p ^ linear(ell, 6)) & (q ^ linear(m, 6)))
            if high_shadow(target, 6) == 0:
                result[(ell << 4) | m] = target
    return result

def readout(mask, wires):
    require(0 <= mask < (1 << len(wires)))
    ans = 0
    for j, wire in enumerate(wires):
        if mask >> j & 1:
            ans ^= wire
    return ans

def check_table(core, target, slopes, gates, outputs, budget):
    require(len(slopes) == len(outputs) and len(gates) <= budget)
    wires = [linear(1 << i, 6) for i in range(6)] + list(core)
    for i, j in gates:
        require(0 < i < 64 and 0 < j < 64)
        wires.append(linear(i, 6) & linear(j, 6))
    for s, out in zip(slopes, outputs):
        require(readout(out, wires) == target[s])

def checked_symmetries(core, target, transformations):
    p, q = core
    group = []
    for rows, a, b in transformations:
        require(len(rows) == 4 and all(0 < v < 16 for v in rows))
        image = [sum(parity(x & row) << i for i, row in enumerate(rows)) for x in range(16)]
        require(len(set(image)) == 16 and {a, b, a ^ b} == {1, 2, 3})
        P, Q = quadratic(p, 4), quadratic(q, 4)
        P2, Q2 = (sum(((t >> y) & 1) << x for x, y in enumerate(image)) for t in (P, Q))
        changed = [0, P2, Q2, P2 ^ Q2]
        for old, new in ((P, changed[a]), (Q, changed[b])):
            error = anf(old ^ new, 4)
            require(all(x.bit_count() <= 1 for x in range(16) if error >> x & 1))
        lin = []
        for i in range(16):
            changed_l = sum(parity(i & y) << x for x, y in enumerate(image))
            mask = next(j for j in range(16) if linear(j, 4) == changed_l)
            lin.append(mask)
        action = {}
        for s in target:
            left, right = lin[s >> 4], lin[s & 15]
            vals = [0, left, right, left ^ right]
            action[s] = (vals[a] << 4) | vals[b]
        require(set(action) == set(action.values()))
        group.append(action)
    return group

def cover():
    with gzip.open(Path(__file__).with_name("shift-subsets.json.gz"), "rt") as src:
        records = json.load(src)
    require([r["core"] for r in records] == [[1,2], [1,12], [1,32], [12,22]])
    for record in records:
        p, q = record["core"]
        d = 3 if (p, q) == (1, 2) else 4
        counts = (3,) if d == 3 else (3,4,5,6)
        target = differences(p, q, d)
        require(len(target) == (32 if d == 3 else 16))
        core = core_tables(p, q)
        actions = checked_symmetries((p, q), target, record["symmetries"])
        visited = set()
        for slopes, gates, outputs in record["circuits"]:
            root = tuple(slopes)
            require(0 not in slopes and sorted(set(slopes)) == slopes and len(slopes) in counts)
            require(root not in visited)
            check_table(core, target, slopes, gates, outputs, len(slopes) + 2)
            queue = [root]
            visited.add(root)
            for s in queue:
                for other in [tuple(sorted(g[i] for i in s)) for g in actions] + [
                    tuple(sorted(j ^ i for j in (0,) + s if j != i)) for i in s
                ]:
                    if other not in visited:
                        visited.add(other)
                        queue.append(other)
        expected = {chart for r in counts for chart in combinations(sorted(set(target)-{0}), r)}
        require(visited == expected)
        if d == 3:
            row = record["whole"]
            check_table(core, target, sorted(target), row["gates"], row["outputs"], 6)
        print("Core", (p,q), "charts", len(visited), "literal representatives", len(record["circuits"]))

if __name__ == "__main__":
    cover()
