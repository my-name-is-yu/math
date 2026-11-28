#!/usr/bin/env python3
"""Recompute the rank-one budget statistic from the published physical history.

Reads only the fixed coefficient table. Checks degree using subset parity
and, independently, the exhaustive constancy of second differences. This
audit covers the published six-AND history, rather than searches for other
representations of the same gate values.
"""
from itertools import product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

path = Path(__file__).with_name("transfer-gap") / "certificate.json"
data = json.loads(path.read_text())
n = data["inputs"]
gates = data["unrestricted"]["gates"]
width = 1 << n


def values_from_rows():
    rows = [[] for _ in gates]
    for x in range(width):
        state = x
        for i, (left,right) in enumerate(gates):
            assert 0 <= left < 1 << (n+i) and 0 <= right < 1 << (n+i)
            l, r = (left & state).bit_count()%2, (right & state).bit_count()%2
            out = l*r
            rows[i].append((l,r,out))
            state |= out << (n+i)
    return [tuple(zip(*row)) for row in rows]


def anf(values):
    result=set()
    for mask in range(width):
        subtotal = 0
        subset = mask
        while True:
            subtotal ^= values[subset]
            if not subset:
                break
            subset = (subset-1)&mask
        if subtotal:
            result.add(mask)
    return result


def semantic_quad(f):
    for u,v in product(range(width),repeat=2):
        constant = f[0] ^ f[u] ^ f[v] ^ f[u^v]
        if any(f[x] ^ f[x^u] ^ f[x^v] ^ f[x^u^v] != constant for x in range(width)):
            return False
    return True


def main():
    rows = values_from_rows()
    degrees=[]
    high=[]
    charges=[]
    for left,right,gate in rows:
        polys = [anf(f) for f in (left,right,gate)]
        ds = tuple(max((m.bit_count() for m in q),default=-1) for q in polys)
        facts = tuple(semantic_quad(f) for f in (left,right,gate))
        assert facts == tuple(d <= 2 for d in ds)
        degrees.append(ds)
        high.append({m for m in polys[2] if m.bit_count()>2})
        charges.append(int(facts[0] and facts[1] and not facts[2]))
    assert degrees == [(1,1,2)]*3 + [(2,2,4)]*3
    assert high[:3] == [set()]*3 and high[3] and all(h == high[3] for h in high[3:])
    assert charges == [0,0,0,1,1,1]
    assert sum(charges) == sum(bool(t) for t in high) == 3
    print("Gate degrees (left, right, output):", degrees)
    print("All operand and gate degree categories independently checked by second differences")
    print("High rank: 1. High-valued gates: 3. Quadratic-quadratic high births: 3. Bound: 6+3-2 = 7")


if __name__ == "__main__":
    main()
