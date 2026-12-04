"""Check weighted two-tuple tables with variables shared by arbitrarily many tables."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import prod
from pathlib import Path
from random import Random

spec = spec_from_file_location("codes", Path(__file__).with_name("explore3-code.py"))
codes = module_from_spec(spec)
spec.loader.exec_module(codes)


def agreement(tables, selection):
    assignment = {}
    for (scope, rows), choice in zip(tables, selection):
        for variable, value in zip(scope, rows[choice][0]):
            if assignment.setdefault(variable, value) != value:
                return False
    return True


def binary(tables):
    n = len(tables)
    edges = [[] for _ in range(n + 1)]

    def equation(i, j, bit):
        edges[i].append((j, bit))
        edges[j].append((i, bit))

    occurrences = {}
    for i, (scope, rows) in enumerate(tables):
        for j, var in enumerate(scope):
            values = tuple(row[0][j] for row in rows)
            if var not in occurrences:
                occurrences[var] = (i, values)
                continue
            h, prior = occurrences[var]
            allowed = [(a,b) for a,b in product(range(2),repeat=2) if values[a] == prior[b]]
            if not allowed:
                return 0
            if len(allowed) == 4:
                continue
            if len({a for a,b in allowed}) == 1:
                equation(i, n, allowed[0][0])
            if len({b for a,b in allowed}) == 1:
                equation(h, n, allowed[0][1])
            if len({a ^ b for a,b in allowed}) == 1:
                equation(i, h, allowed[0][0] ^ allowed[0][1])

    values = {}
    result = 1
    for root in (n, *range(n)):
        if root in values:
            continue
        values[root] = 0
        stack = [root]
        ways = [1, 1]
        while stack:
            i = stack.pop()
            if i != n:
                for flip in (0,1):
                    ways[flip] *= tables[i][1][values[i] ^ flip][1]
            for j, bit in edges[i]:
                val = values[i] ^ bit
                if j not in values:
                    values[j] = val
                    stack.append(j)
                elif values[j] != val:
                    return 0
        result *= ways[0] if root == n else sum(ways)
    return result


def main():
    rng = Random(107354)
    _, plans = codes.plans(7)
    cases = surviving = 0
    for n in range(1, 8):
        for planted in (False, True):
            for _ in range(6):
                ground = list(range(n + 2))
                assignment = [rng.randrange(3) for _ in ground]
                tables = []
                for i in range(n):
                    scope = [0, *rng.sample(ground[1:], rng.randrange(1, min(n+2,4)))]
                    rows = [(tuple(assignment[v] if planted and j == 0 else rng.randrange(3)
                                   for v in scope),rng.choice((-2,-1,1,3))) for j in range(3)]
                    tables.append((scope,rows))
                direct = sum(prod(rows[c][1] for (_,rows),c in zip(tables,choice))
                             for choice in product(range(3),repeat=n) if agreement(tables,choice))
                compressed = 0
                for w,vec in codes.restrictions(n,plans):
                    pairs = [(scope,[(word,m*h) for (word,m),h in zip(rows,v) if h])
                             for (scope,rows),v in zip(tables,vec)]
                    compressed += w * binary(pairs)
                assert compressed == direct
                cases += 1
                surviving += bool(direct)
    print('high-sharing signed table systems', cases, 'nonzero', surviving)


if __name__ == '__main__':
    main()
