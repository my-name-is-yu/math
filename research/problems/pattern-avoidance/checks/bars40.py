"""Construct the three single-rail matrices in Lean and test actual supported permutations."""
from dataclasses import dataclass
from itertools import product
from classes39 import all_covers, has2143, lds, sign


@dataclass
class Bars:
    bars: list  # horizontal closed intervals, in height order
    edges: list  # triples (x, lower vertex, upper vertex)

    def schedule(self):
        coordinates = sorted({x for interval in self.bars for x in interval} |
                             {x for x, _, _ in self.edges})
        rank = {x: i for i, x in enumerate(coordinates)}
        stride = len(self.edges) + 1
        m = len(coordinates) * stride
        first = [stride*rank[left] for left, _ in self.bars]
        last = [stride*rank[right]+stride-1 for _, right in self.bars]
        events = {}
        for j, (x, a, b) in enumerate(self.edges):
            t = stride*rank[x]+j
            assert a < b and first[a] <= t <= last[a] and first[b] <= t <= last[b]
            assert all(t < first[w] or last[w] < t for w in range(a+1, b))
            events[t] = a, b
        return m, first, last, events

    def independent_count(self):
        return sum(all(not (bits[a] and bits[b]) for _, a, b in self.edges)
                   for bits in product((False, True), repeat=len(self.bars)))


def baseline_matrix(bars, spiral):
    m, first, last, events = bars.schedule()
    v = len(first)
    radix = 8*v+8
    bound = (8*m+8)*radix
    lengths = [8*(hi-lo)+7 for lo, hi in zip(first, last)]
    slots = [(a, i) for a, length in enumerate(lengths) for i in range(length)]
    slots += [('guard', t) for t in range(8*m)]
    if spiral:
        slots += [('middle', i) for i in (0, 1)]

    def key(slot, is_row):
        a, i = slot
        if a == 'guard':
            t = i
        elif a == 'middle':
            t = 8*m+4
        else:
            t = 8*first[a]+i
        axis = t + (t % 2 if is_row else 1-t % 2)
        if a == 'middle':
            local = i
        elif a == 'guard':
            local = 8*v+5+t % 2
        else:
            bit = t % 2
            if axis in (8*first[a], 8*last[a]+7):
                bit = 0
            edge = events.get(axis//8) if axis % 8 in (4, 5) else None
            if bit:
                local = 8*a+1
            elif edge and a == edge[1]:
                local = 8*edge[0]+3
            else:
                local = 8*a+4
        z = axis*radix+local
        return 2*bound-z if spiral and axis % 4 >= 2 else z

    def turn(slot):
        a, i = slot
        if isinstance(a, str):
            return slot
        r = max(i-1, 0) if i % 2 == 0 else i+1
        c = min(r+1, lengths[a]-1) if r % 2 == 0 else r-1
        return a, c

    ranks = []
    for is_row in (True, False):
        keys = [key(slot, is_row) for slot in slots]
        assert len(set(keys)) == len(keys)
        ranks.append({slot: i for i, slot in enumerate(sorted(slots, key=lambda p: key(p, is_row)))})
    rows, cols = ranks
    out = [set() for _ in slots]
    base = [0]*len(slots)
    for slot in slots:
        out[rows[slot]].update((cols[slot], cols[turn(slot)]))
        base[rows[slot]] = cols[slot]
    return out, sign(base)


def build(bars, pattern):
    rows, common = baseline_matrix(bars, spiral=(pattern == '2143'))
    n = len(rows)
    if pattern == '2143':
        pad = int(common != (-1)**((n+2)*(n+1)//2))
        rows += [{n+pad}, {n+1-pad}]
        return [{n+1-j for j in row} for row in rows]
    pad = int(common == -1)
    rows += [{n+pad}, {n+1-pad}]
    if pattern == '321':
        return rows
    assert pattern == '1234'
    n = len(rows)
    pad_len = 1 if n*(n-1)//2 % 2 == 0 else 2
    return ([{n-1-j for j in row} for row in rows] +
            [{j} for j in reversed(range(n, n+pad_len))])


def verify():
    fixtures = {
        'empty': Bars([], []),
        'isolated': Bars([(0, 0)], []),
        'edge+isolated': Bars([(1, 1), (1, 1), (1, 1)], [(1, 0, 1)]),
        'parallel pair': Bars([(1, 1)]*2, [(1, 0, 1), (1, 0, 1)]),
        'two edges same x': Bars([(1, 1)]*4, [(1, 0, 1), (1, 2, 3)]),
        'two edges share endpoint at same x': Bars([(1, 1)]*3, [(1, 1, 2), (1, 0, 1)]),
        'path4': Bars([(0, 0), (0, 1), (1, 2), (2, 2)], [(0, 0, 1), (1, 1, 2), (2, 2, 3)]),
        'star5+isolate': Bars([(0, 3), (3, 3), (2, 2), (1, 1), (0, 0), (3, 3)],
                              [(0, 0, 4), (1, 0, 3), (2, 0, 2), (3, 0, 1)]),
    }
    print('graph | independent sets | orders 321,2143,1234 | supported per matrix')
    for name, bars in fixtures.items():
        sizes = []
        want = bars.independent_count()
        for pattern in ('321', '2143', '1234'):
            rows = build(bars, pattern)
            sizes.append(len(rows))
            total = unsigned = signed = 0
            for p in all_covers(rows):
                total += 1
                good = (lds(p)<3 if pattern == '321' else
                        not has2143(p) if pattern == '2143' else lds(p[::-1])<4)
                assert sign(p) == 1
                if good:
                    unsigned += 1
                    signed += sign(p)
            assert total == 2**len(bars.bars)
            assert signed == unsigned == want
        print(name, want, sizes, total, sep=' | ')


if __name__ == '__main__':
    verify()
