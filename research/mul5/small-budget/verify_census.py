"""Independently enumerate the normalized schedules in Boolean ANF and replay the covers."""

import gzip
import json
from itertools import combinations
from pathlib import Path

N = 8
PAIRS = tuple(combinations(range(N), 2))
D = 1 << 3
LOW_MASK = sum(1 << mask for mask in range(1 << N) if mask.bit_count() <= 2)
AFFINE_MASK = sum(1 << mask for mask in range(1 << N) if mask.bit_count() <= 1)


def terms(bits):
    while bits:
        one = bits & -bits
        yield one.bit_length() - 1
        bits ^= one


def product(f, g):
    # A monomial product takes the union of its two variable sets.
    out = 0
    right = tuple(terms(g))
    for a in terms(f):
        for b in right:
            out ^= 1 << (a | b)
    return out


def combinations_of(rows):
    values = [0]
    for r in rows:
        values.extend([p ^ r for p in values])
    return values


def residual(v, basis):
    for pivot in basis:
        v = min(v, v ^ pivot)
    return v


def echelon(rows):
    # Largest coefficient first. Reduction chooses the least integer in the coset.
    out = []
    for row in rows:
        p = residual(row, out)
        if p:
            out.append(p)
            out.sort(reverse=True)
    return out


def pivot_products(used, low, high):
    space = echelon(low + high)
    high_space = echelon([h & ~LOW_MASK for h in high])
    left, right = 1 << (1 << used), 1 << (1 << (used + 1))
    wires = combinations_of(low + high)
    answers = set()
    for p in wires:
        for q in wires:
            f = product(left ^ p, right ^ q) & ~AFFINE_MASK
            if residual(f & ~LOW_MASK, high_space):
                answers.add(residual(f, space))
    return answers


def new_low(used, low, high):
    corrected = {h & ~LOW_MASK: h for h in combinations_of(high)}
    low_basis = echelon(low)
    fresh = 1 << (1 << used)
    answers = set()
    for p in combinations_of(low + high):
        # The second operand has zero nonlinear part by the coefficient of the fresh bit.
        factors = [product(fresh ^ p, 1 << (1 << i)) for i in range(used)]
        for g in combinations_of(factors):
            h = corrected.get(g & ~LOW_MASK)
            if h is not None:
                q = residual((g ^ h) & ~AFFINE_MASK, low_basis)
                if q:
                    answers.add(q)
    return answers


def coefficient_word(q):
    return sum(((q >> ((1 << i) | (1 << j))) & 1) << k for k, (i, j) in enumerate(PAIRS))


def terminal_spaces(pattern):
    found = set()

    def extend(steps, used, low, high):
        if not steps:
            a, b = (coefficient_word(r) & ~1 for r in low[1:])
            words = sorted((a, b, a ^ b))
            if not words[0] or words[0] == words[1]:
                raise ValueError("dependent terminal forms")
            found.add(tuple(words[:2]))
        elif steps[0] == 'H':
            for g in pivot_products(used, low, high):
                extend(steps[1:], used + 2, low, high + [g])
        else:
            for g in new_low(used, low, high):
                extend(steps[1:], used + 1, low + [g], high)

    extend(pattern, 2, [D], [])
    return found


def cube_word(mask):
    return sum(((x & mask).bit_count() % 2) << x for x in range(256))


LINEAR = tuple(cube_word(m) for m in range(256))
MONOMIALS = tuple(LINEAR[1 << i] & LINEAR[1 << j] for i, j in PAIRS)


def evaluate_record(row):
    gates = row['gates']
    if len(gates) > 5:
        raise ValueError("excess product count")
    wires = [LINEAR[1 << i] for i in range(N)]
    for a, b in gates:
        if not (0 <= a < 256 and 0 <= b < 256):
            raise ValueError("nonlinear or out-of-range operand")
        wires.append(LINEAR[a] & LINEAR[b])
    target = row['target']
    outputs = row['outputs']
    if len(outputs) != 3 or len(target) != 3 or target[0] != 1:
        raise ValueError("bad target or readout count")
    for q, readout in zip(target, outputs):
        if not (0 <= q < 1 << len(PAIRS) and 0 <= readout < 1 << len(wires)):
            raise ValueError("out-of-range word")
        expected = 0
        for k in terms(q):
            expected ^= MONOMIALS[k]
        actual = 0
        for k in terms(readout):
            actual ^= wires[k]
        if actual != expected:
            raise ValueError(f"readout differs on input {next(terms(actual ^ expected))}")
    return tuple(target[1:])


def main():
    a = terminal_spaces('HHQQ')
    b = terminal_spaces('HQHQ')
    covered = set()
    path = Path(__file__).with_name('census-circuits.jsonl.gz')
    with gzip.open(path, 'rt') as stream:
        for line in stream:
            target = evaluate_record(json.loads(line))
            if target in covered:
                raise ValueError(f"duplicate terminal space {target}")
            covered.add(target)
    if (len(a), len(b), len(a & b)) != (22320, 5020, 0) or covered != a | b:
        raise ValueError("certificate manifest differs from independent schedule enumeration")
    print(f"{len(a)} HHQQ and {len(b)} HQHQ terminal spaces, "
          f"{len(covered)} flat circuits checked on all 256 inputs")


if __name__ == '__main__':
    main()
