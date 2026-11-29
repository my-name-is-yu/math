"""Verify the full low-operand bank with ANF multiplication and scalar circuit replay."""

import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
MUL5 = HERE.parents[1]
HIGH = sum(1 << i for i in range(64) if i.bit_count() > 2)
QUAD = sum(1 << i for i in range(64) if i.bit_count() == 2)


def terms(n):
    while n:
        p = n & -n
        yield p.bit_length() - 1
        n ^= p


def product(p, q):
    monomials = tuple(terms(p))
    out = 0
    for j in terms(q):
        for i in monomials:
            out ^= 1 << (i | j)
    return out


def choose(mask, bank):
    acc = 0
    for j in terms(mask):
        acc ^= bank[j]
    return acc


def all_sums(rows):
    words = [0]
    for w in rows:
        words += [w ^ x for x in words]
    return words


def literal_record(gates, record):
    a, b = record['operands']
    for x in range(64):
        state = x
        for i, (l, r) in enumerate(gates):
            bit = (l & state).bit_count() & (r & state).bit_count() & 1
            state |= bit << (6 + i)
        # Bank order is inputs, three prefix gates, then the two old returns.
        h = (state >> 9) & 1
        low_mask = (state & 511) | (((state >> 10 & 1) ^ h) << 9) | (((state >> 11 & 1) ^ h) << 10)
        appended = (a & low_mask).bit_count() & (b & low_mask).bit_count() & 1
        expected = ((low_mask >> 6) & 31) | ((appended ^ h) << 5)
        flat = x
        for i, (l, r) in enumerate(record['gates']):
            if not (0 <= l < 64 and 0 <= r < 64):
                raise ValueError('invalid flat operand')
            flat |= ((l & x).bit_count() & (r & x).bit_count() & 1) << (6 + i)
        ys = record['outputs']
        if len(ys) != 6 or any(y < 0 or y >> (6 + len(record['gates'])) for y in ys):
            raise ValueError('invalid readout')
        if sum(((flat & y).bit_count() & 1) << i for i, y in enumerate(ys)) != expected:
            raise ValueError(f'incorrect flat circuit at input {x}')


def seven_possible(target, blades):
    # For a six-dimensional target the quotient may contain at most one extra direction.
    t = set(all_sums(target))
    if len(t) != 64:
        raise ValueError('expected a six-dimensional target')
    buckets = defaultdict(list)
    for d in blades:
        buckets[min(d ^ w for w in t)].append(d)
    zero = buckets.pop(0, [])
    for group in [[], *buckets.values()]:
        span = {0}
        for b in zero + group:
            if b not in span:
                span |= {v ^ b for v in span}
        if t <= span:
            return True
    return False


def check_chart(gates, records):
    inputs = [1 << (1 << i) for i in range(6)]
    polys = inputs.copy()
    for a, b in gates:
        polys.append(product(choose(a, polys), choose(b, polys)))
    u = [*polys[6:9], polys[9] ^ polys[10], polys[9] ^ polys[11]]
    bank = inputs + u
    if len(set(all_sums(bank))) != 2048 or any(v & HIGH for v in bank):
        raise ValueError('the low bank does not have its specified rank and degree')
    high = polys[9] & HIGH
    if max(m.bit_count() for m in terms(high)) != 4:
        raise ValueError('the anchor has incorrect degree')
    # For each left operand, compute all right products by linear extension
    # of the 11 products by basis wires. Count factor planes once in sorted order.
    lines = all_sums(bank)
    qualifying = {}
    plane_count = 0
    for a in range(1, 2048):
        products = all_sums([product(lines[a], w) for w in bank])
        for b in range(a + 1, 2048):
            if b < (a ^ b):
                plane_count += 1
                if products[b] & HIGH == high:
                    qualifying[a, b] = (products[b] ^ polys[9]) & QUAD
    if plane_count != 698027 or len(qualifying) != 16 or any(a >= 512 or b >= 512 for a,b in qualifying):
        raise ValueError('unexpected factor-plane census')
    affine = all_sums(inputs)
    blades = {product(a, b) & QUAD for a, b in combinations(affine[1:], 2)}
    if len(blades) != 651:
        raise ValueError('invalid blade set')
    prior = [v & QUAD for v in u]
    before = all_sums(prior)
    seen = set()
    optima = {}
    for rec in records:
        key = tuple(rec['operands'])
        if key in seen or key not in qualifying:
            raise ValueError('bad factor-plane manifest')
        seen.add(key)
        literal_record(gates, rec)
        q = min(qualifying[key] ^ p for p in before)
        # Both cores contain their published outputs of quadratic optimum seven.
        optimum = 7 if q == 0 or seven_possible(prior + [q], blades) else 8
        if len(rec['gates']) != optimum:
            raise ValueError(f'expected exact cost {optimum} at {key}')
        optima[q] = optimum
    if seen != qualifying.keys() or len(optima) != 13:
        raise ValueError('incomplete return manifest')
    return Counter(optima.values())


def main():
    f = json.loads((MUL5 / 'transfer-followup/circuits.json').read_text())['6']['general']
    g = json.loads((MUL5 / 'rank-one-budget/transfer-gap/certificate.json').read_text())['unrestricted']
    tables = json.loads((HERE / 'feedback-circuits.json').read_text())
    for name, core in [('F', f), ('G', g)]:
        print(name, '698027 planes, 16 returns, exact costs by distinct coset:',
              sorted(check_chart(core['gates'], tables[name]).items()))


if __name__ == '__main__':
    main()
