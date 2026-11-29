"""Audit Jeon–Baek–Kim's example/*.py files without executing downloaded code.

Pass the zip of commit 303c00e21158e0b833593239a791f5f4f48ad048 from
https://github.com/lemontrr/MCoptimal/archive/303c00e21158e0b833593239a791f5f4f48ad048.zip
"""

import ast
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import sys
from zipfile import ZipFile

REV = '303c00e21158e0b833593239a791f5f4f48ad048'


def anf(table, n):
    coeff = [(table >> idx) & 1 for idx in range(1 << n)]
    for j in range(n):
        for idx in range(1 << n):
            if idx & (1 << j):
                coeff[idx] ^= coeff[idx ^ (1 << j)]
    return {idx for idx, bit in enumerate(coeff) if bit}


def read_circuit(source):
    program = ast.parse(source)
    # Every example also prints its expected truth table as a list literal.
    table, = [ast.literal_eval(s.value.args[0]) for s in program.body
              if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
              and isinstance(s.value.func, ast.Name) and s.value.func.id == 'print'
              and isinstance(s.value.args[0], ast.List)]
    n = (len(table) - 1).bit_length()
    assert len(table) == 1 << n
    full = (1 << len(table)) - 1
    signals = {'x': [sum(((i >> j) & 1) << i for i in range(len(table)))
                     for j in range(n)], 'g': {}, 'y': {}}

    def truth(expression):
        if isinstance(expression, ast.Constant) and expression.value in (0, 1):
            return full * expression.value
        if isinstance(expression, ast.Subscript):
            return signals[expression.value.id][expression.slice.value]
        if isinstance(expression, ast.BinOp):
            a = truth(expression.left)
            b = truth(expression.right)
            if isinstance(expression.op, ast.BitXor):
                return a ^ b
            if isinstance(expression.op, ast.BitAnd):
                return a & b
        raise ValueError(ast.dump(expression))

    loop, = [s for s in program.body if isinstance(s, ast.For)]
    for s in loop.body:
        if not isinstance(s, ast.Assign) or not isinstance(s.targets[0], ast.Subscript):
            continue
        out, = s.targets
        typ = out.value.id
        assert typ in ('g', 'y')
        idx = out.slice.value
        assert idx not in signals[typ]
        # Witness AND budget refers to the number of binary products, not the variable names.
        assert sum(isinstance(node, ast.BitAnd) for node in ast.walk(s.value)) == (typ == 'g')
        signals[typ][idx] = truth(s.value)
    assert set(signals['y']) == set(range(n))
    for i in range(len(table)):
        assert sum(((y >> i) & 1) << j for j, y in signals['y'].items()) == table[i]
    return n, signals['g'].values(), signals['y'].values()


def remainder(vector, basis):
    for row in basis:
        vector = min(vector, vector ^ row)
    return vector


def echelon(vectors):
    rows = []
    for vector in vectors:
        new = remainder(vector, rows)
        if new:
            rows = sorted([min(row, row ^ new) for row in rows] + [new], reverse=True)
    return tuple(rows)


@cache
def products(n):
    pairs = list(combinations(range(n), 2))
    return {sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
                for k, (i, j) in enumerate(pairs))
            for a in range(1 << n) for b in range(1 << n)} - {0}


def flat_witness(target, n, count):
    candidates = products(n)
    spaces = {target}
    while spaces:
        larger = set()
        for space in spaces:
            inside, outside = [], set()
            for prod in candidates:
                quotient = remainder(prod, space)
                if quotient:
                    outside.add(quotient)
                else:
                    inside.append(prod)
            if echelon(inside) == space:
                chosen = []
                for prod in inside:
                    if remainder(prod, echelon(chosen)):
                        chosen.append(prod)
                assert len(chosen) <= count
                assert all(p in candidates for p in chosen)
                assert all(remainder(t, echelon(chosen)) == 0 for t in target)
                return chosen
            if len(space) < count:
                larger.update(echelon((*space, quotient)) for quotient in outside)
        spaces = larger
    raise AssertionError('No equal-cost flat witness in this corpus')


def run(archive):
    files = sorted(p for p in archive.namelist()
                   if p.startswith('MCoptimal-' + REV + '/example/') and p.endswith('.py'))
    stats, high = Counter(), Counter()
    for path in files:
        n, gates, outputs = read_circuit(archive.read(path))
        forms = [anf(out, n) for out in outputs]
        degree = max(v.bit_count() for form in forms for v in form)
        if degree != 2:
            continue
        maxgate = max(v.bit_count() for g in gates for v in anf(g, n))
        stats[n, maxgate] += 1
        if maxgate <= 2:
            continue
        pairs = list(combinations(range(n), 2))
        target = echelon(sum((int(((1 << i) | (1 << j)) in form)) << k
                             for k, (i, j) in enumerate(pairs)) for form in forms)
        witness = flat_witness(target, n, len(gates))
        high[n, len(gates), len(witness)] += 1
    print('Circuits checked:', len(files))
    print('Quadratic maps, by (input bits, greatest gate degree):', sorted(stats.items()))
    print('High-gate witnesses, by (input bits, supplied count, flat witness count):', sorted(high.items()))
    assert len(files) == 222
    assert stats == {(5,2): 77, (5,3): 23, (5,4): 3, (6,2): 10}
    assert high == {(5,4,4): 5, (5,5,5): 5, (5,6,6): 7, (5,7,7): 9}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable certificate checks')
    with ZipFile(Path(sys.argv[1])) as archive:
        run(archive)
