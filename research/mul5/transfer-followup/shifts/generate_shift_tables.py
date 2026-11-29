"""Regenerate both positive certificate files. Pass the built C++ constructor and an output directory."""
import argparse
from collections import deque
from functools import reduce
import gzip
from itertools import combinations, permutations
import json
from operator import xor
from pathlib import Path
import subprocess

PAIRS4 = tuple(combinations(range(4), 2))
PAIRS6 = tuple(combinations(range(6), 2))

def total(xs):
    return reduce(xor, xs, 0)

def blade(a, b, pairs):
    return sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
               for k, (i, j) in enumerate(pairs))

def substituted(f, rows):
    return total(blade(rows[i], rows[j], PAIRS4)
                 for k, (i, j) in enumerate(PAIRS4) if (f >> k) & 1)

def cubic(f, a):
    return total(1 << ((1 << i) | (1 << j) | (1 << m))
                 for k, (i, j) in enumerate(PAIRS4) if (f >> k) & 1
                 for m in range(4) if m not in (i, j) and (a >> m) & 1)

def slopes(p, q):
    return [s for s in range(256) if cubic(p, s & 15) == cubic(q, s >> 4)]

def symmetries(p, q, n, compatible):
    index = {s: i for i, s in enumerate(compatible)}
    actions = {}
    for rows in permutations(range(1, 1 << n), n):
        images = [total(rows[i] for i in range(n) if (x >> i) & 1) for x in range(1 << n)]
        if len(set(images)) != 1 << n:
            continue
        full = rows if n == 4 else rows + (8,)
        left, right = substituted(p, full), substituted(q, full)
        changed = [0, left, right, left ^ right]
        if p not in changed or q not in changed:
            continue
        a, b = changed.index(p), changed.index(q)
        action = []
        for s in compatible:
            l, m = images[s >> 4], images[s & 15]
            pair = [0, l, m, l ^ m]
            action.append(index[(pair[a] << 4) | pair[b]])
        actions[tuple(action)] = [list(full), a, b]
    generators = []
    group = {tuple(range(len(compatible)))}
    for g, record in actions.items():
        if g in group:
            continue
        generators.append((g, record))
        todo = deque(group)
        while todo:
            h = todo.popleft()
            for f, _ in generators:
                k = tuple(f[i] for i in h)
                if k not in group:
                    group.add(k)
                    todo.append(k)
    return generators

def charts(compatible, generators, counts):
    # Enumerating the sorted elements of a binary subspace respects addition of their indices.
    assert all(compatible[i ^ j] == a ^ b for i, a in enumerate(compatible)
               for j, b in enumerate(compatible))
    for count in counts:
        seen = set()
        for root in combinations(range(1, len(compatible)), count):
            if root in seen:
                continue
            yield tuple(compatible[i] for i in root)
            seen.add(root)
            orbit = [root]
            for s in orbit:
                moved = [tuple(sorted(g[i] for i in s)) for g, _ in generators]
                moved.extend(tuple(sorted([i] + [i ^ j for j in s if j != i])) for i in s)
                for image in moved:
                    if image not in seen:
                        seen.add(image)
                        orbit.append(image)

LINEAR = [sum(((x & i).bit_count() % 2) << x for x in range(64)) for i in range(64)]
FACTORS = {blade(i, j, PAIRS6): [i, j] for i, j in combinations(range(1, 64), 2)}

def core_truth(f):
    return total(LINEAR[1 << i] & LINEAR[1 << j]
                 for k, (i, j) in enumerate(PAIRS4) if (f >> k) & 1)

def output_masks(p, q, shifts, gates):
    P, Q = core_truth(p), core_truth(q)
    wires = [LINEAR[1 << i] for i in range(6)] + [P, Q]
    wires.extend(LINEAR[i] & LINEAR[j] for i, j in gates)
    pivots = {}
    def reduce_value(value, mask):
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                break
            x, y = pivots[pivot]
            value ^= x
            mask ^= y
        return value, mask
    for i, v in enumerate(wires):
        x, m = reduce_value(v, 1 << i)
        if x:
            pivots[x.bit_length() - 1] = x, m
    pp, qq = P ^ LINEAR[16], Q ^ LINEAR[32]
    masks = []
    for s in shifts:
        v = (pp & qq) ^ ((pp ^ LINEAR[s >> 4]) & (qq ^ LINEAR[s & 15]))
        x, m = reduce_value(v, 0)
        if x:
            raise ValueError("constructor supplied an incomplete cover")
        masks.append(m)
    return masks

def generate(constructor, destination):
    records = []
    for p, q, n in ((1, 2, 3), (1, 12, 4), (1, 32, 4), (12, 22, 4)):
        k = slopes(p, q)
        gens = symmetries(p, q, n, k)
        todo = list(charts(k, gens, (3,) if n == 3 else (3, 4, 5, 6)))
        requests = ''.join(' '.join(map(str, (p, q, len(s), *s))) + '\n' for s in todo)
        response = subprocess.run([constructor], input=requests, text=True, check=True, stdout=subprocess.PIPE)
        cert = []
        for s, line in zip(todo, response.stdout.splitlines(), strict=True):
            gates = [FACTORS[int(x)] for x in line.split()]
            cert.append([s, gates, output_masks(p, q, s, gates)])
        item = dict(core=[p, q], symmetries=[c for _, c in gens], circuits=cert)
        if n == 3:
            pairs = [(1,16),(1,32),(2,16),(4,32),(48,6),(2,4)]
            gates = [FACTORS[blade(a, b, PAIRS6)] for a, b in pairs]
            item['whole'] = dict(gates=gates, outputs=output_masks(p, q, k, gates))
        records.append(item)
    destination.mkdir(parents=True, exist_ok=True)
    data = json.dumps(records, separators=(',', ':')).encode()
    (destination / 'shift-subsets.json.gz').write_bytes(gzip.compress(data, mtime=0))

    # Three simultaneous circuits, each selected without optimizing its listed gate count.
    full_gates = {
        (1, 12): [[1,12], [3,8], [1,16], [2,16], [4,16], [8,16], [1,32], [2,32]],
        (1, 32): [[4,5],[8,9],[16,17],[4,6],[8,10],[16,18],[32,36],[32,40]],
        (12,22): [[2,3],[4,5],[8,9],[8,12],[32,48],[34,51],[35,49],[44,56],[36,60]],
    }
    full = []
    for (p, q), gates in full_gates.items():
        s = slopes(p, q)
        outs = [[v >> 4, v & 15, mask] for v, mask in zip(s, output_masks(p, q, s, gates))]
        full.append(dict(core=[p, q], gates=gates, outputs=outs))
    (destination / 'shift-circuits.json').write_text(json.dumps(full, indent=2) + '\n')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('constructor', type=Path)
    parser.add_argument('output_directory', type=Path)
    parsed = parser.parse_args()
    generate(parsed.constructor.resolve(), parsed.output_directory)
