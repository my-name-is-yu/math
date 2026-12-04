#!/usr/bin/env python3
"""Exhaustive F_2 CP ranks of principal-minor tensors, n=2,3,4.

Tensor bit S is det A[S,S]; matrix bit (i*n+j) is A[i,j].
BFS in the additive tensor space uses every nonzero pure tensor as a generator.
"""
from collections import Counter, deque
from itertools import product, permutations


def pure_tensors(n):
    out = []
    for factors in product((1, 2, 3), repeat=n):
        t = 0
        for s in range(1 << n):
            if all((factors[i] >> ((s >> i) & 1)) & 1 for i in range(n)):
                t |= 1 << s
        out.append(t)
    assert len(set(out)) == 3**n
    return out


def bfs(n):
    generators = pure_tensors(n)
    dist = [-1] * (1 << (1 << n))
    dist[0] = 0
    q = deque([0])
    while q:
        x = q.popleft()
        for g in generators:
            y = x ^ g
            if dist[y] == -1:
                dist[y] = dist[x] + 1
                q.append(y)
    assert all(d >= 0 for d in dist)
    return dist


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return len(pivots)


def principal_tensor(a, n):
    t = 0
    for s in range(1 << n):
        ids = [i for i in range(n) if s >> i & 1]
        rows = [sum(((a >> (i*n+j)) & 1) << k for k,j in enumerate(ids)) for i in ids]
        if rank(rows) == len(ids):
            t |= 1 << s
    return t


def flatten_rank(t, n, cut):
    left = [i for i in range(n) if cut >> i & 1]
    right = [i for i in range(n) if not (cut >> i & 1)]
    rows = []
    for x in range(1 << len(left)):
        row = 0
        for y in range(1 << len(right)):
            s = sum(((x >> j) & 1) << i for j,i in enumerate(left))
            s |= sum(((y >> j) & 1) << i for j,i in enumerate(right))
            row |= ((t >> s) & 1) << y
        rows.append(row)
    return rank(rows)


def main():
    for n in (2, 3, 4):
        d = bfs(n)
        tensors = Counter(principal_tensor(a, n) for a in range(1 << (n*n)))
        counts = Counter()
        unique = Counter()
        joint = Counter()
        singular = Counter()
        examples = {}
        for a in range(1 << (n*n)):
            t = principal_tensor(a, n)
            r = d[t]
            lb = max(flatten_rank(t, n, cut) for cut in range(1, 1 << n))
            assert lb <= r
            counts[r] += 1
            joint[r, lb] += 1
            if not (t >> ((1 << n)-1) & 1):
                singular[r] += 1
            examples.setdefault(r, (a, t, lb))
        for t in tensors:
            unique[d[t]] += 1
        print(f'n={n} generators={3**n} tensor_space={len(d)} matrix_count={1 << (n*n)} distinct_principal={len(tensors)}')
        print('all tensor ranks:', dict(sorted(Counter(d).items())))
        print('principal matrix ranks:', dict(sorted(counts.items())))
        print('principal distinct ranks:', dict(sorted(unique.items())))
        print('singular A ranks:', dict(sorted(singular.items())))
        print('(CP rank, max flattening rank):', dict(sorted(joint.items())))
        print('examples (matrix bits, tensor bits, flattening bound):', {r: (hex(a), hex(t), lb) for r,(a,t,lb) in sorted(examples.items())})
        print()


if __name__ == '__main__':
    main()
