"""Exact quadratic character counts on affine fibers of CNF and 3-coloring."""
import csv
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
from time import perf_counter


def multiply(a, b):
    result = set()
    for left in a:
        for right in b:
            result ^= {left | right}
    return result


def substitute(poly, bit, expr):
    untouched = {term for term in poly if not term & bit}
    affected = {term ^ bit for term in poly if term & bit}
    return untouched ^ multiply(affected, expr)


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            key = max(row, key=lambda monomial: (monomial.bit_count(), monomial))
            if key not in pivots:
                pivots[key] = row
                break
            row = row ^ pivots[key]
    return pivots


def restrict_affine(rows, variables):
    eliminated = 0
    while True:
        basis = echelon(rows)
        if 0 in basis:
            return None, variables, eliminated
        affine_pivot = next((p for p in basis if p.bit_count() == 1), 0)
        if not affine_pivot:
            return list(basis.values()), variables, eliminated
        affine = basis.pop(affine_pivot) ^ {affine_pivot}
        rows = [substitute(row, affine_pivot, affine) for row in basis.values()]
        variables ^= affine_pivot
        eliminated += 1


def gauss_sum(poly, dim):
    """Sum (-1)^poly over dim bits, including variables absent from poly."""
    paired = 0
    while True:
        edge = next((term for term in poly if term.bit_count() == 2), 0)
        if not edge:
            if any(poly - {0}):
                return 0
            magnitude = 1 << (dim - paired)
            return -magnitude if 0 in poly else magnitude
        x = edge & -edge
        y = edge ^ x
        a = {term ^ x for term in poly if term & x and not term & y}
        b = {term ^ y for term in poly if term & y and not term & x}
        c = {term for term in poly if not term & edge}
        poly = c ^ multiply(a, b)
        paired += 1


def quadratic_count(rows, dim, stats, residue_bits=None):
    rank = len(rows)
    if not rank:
        return 1 << dim if residue_bits is None else (1 << dim) % (1 << residue_bits)
    numerator = 0
    phase = set()
    for index in range(1 << rank):
        if index:
            pivot = (index & -index).bit_length() - 1
            phase ^= rows[pivot]
        numerator += gauss_sum(phase, dim)
    stats["characters"] += 1 << rank
    if residue_bits is not None:
        numerator %= 1 << (rank + residue_bits)
    assert numerator % (1 << rank) == 0
    return numerator >> rank


def explicit_count(rows, variables):
    count = 0
    point = variables
    while True:
        if all(sum((term & point) == term for term in row) % 2 == 0 for row in rows):
            count += 1
        if not point:
            return count
        point = (point - 1) & variables


def common_cubic_divisor(rows, variables):
    """Find a nonzero linear form annihilating all cubic tops by wedge product."""
    pivots = {}
    for row in rows:
        equations = {}
        for term in row:
            if term.bit_count() != 3:
                continue
            external = variables ^ term
            while external:
                bit = external & -external
                external ^= bit
                fourth = term | bit
                equations[fourth] = equations.get(fourth, 0) ^ bit
        for equation in equations.values():
            while equation:
                pivot = 1 << (equation.bit_length() - 1)
                if pivot not in pivots:
                    pivots[pivot] = equation
                    break
                equation ^= pivots[pivot]
    free = variables ^ sum(pivots)
    if not free:
        return 0
    divisor = free & -free
    for pivot, equation in sorted(pivots.items()):
        if (equation & divisor).bit_count() & 1:
            divisor ^= pivot
    return divisor


def hybrid(rows, variables, stats, use_common=True):
    stats["nodes"] += 1
    rows, variables, eliminated = restrict_affine(rows, variables)
    stats["affine"] += eliminated
    if rows is None:
        stats["contradictions"] += 1
        return 0
    dim = variables.bit_count()
    higher = Counter()
    for row in rows:
        for term in row:
            if term.bit_count() > 2:
                remaining = term
                while remaining:
                    bit = remaining & -remaining
                    remaining ^= bit
                    higher[bit] += 1
    if not higher:
        stats["quadratic_leaves"] += 1
        stats["max_quadratic_rank"] = max(stats["max_quadratic_rank"], len(rows))
        if len(rows) <= dim:
            return quadratic_count(rows, dim, stats)
        stats["point_evaluations"] += 1 << dim
        return explicit_count(rows, variables)
    divisor = common_cubic_divisor(rows, variables) if use_common else 0
    if divisor:
        stats["common_divisor"] += 1
        bit = 1 << (divisor.bit_length() - 1)
        expr = {1 << j for j in range(bit.bit_length() - 1) if divisor >> j & 1}
    else:
        bit = max(higher, key=higher.get)
        expr = set()
    return sum(hybrid([substitute(row, bit, value) for row in rows],
                      variables ^ bit, stats, use_common) for value in (expr, expr ^ {0}))


def violation(clause):
    poly = {0}
    for literal in clause:
        bit = 1 << (abs(literal) - 1)
        poly = multiply(poly, {0, bit} if literal > 0 else {bit})
    return poly


def raw_cnf_count(n, clauses):
    count = 0
    for assignment in range(1 << n):
        if all(any(bool(assignment >> (abs(literal) - 1) & 1) == (literal > 0)
                   for literal in clause) for clause in clauses):
            count += 1
    return count


def color_rows(n, edges):
    rows = [{3 << (2 * v)} for v in range(n)]
    for u, v in edges:
        rows.append(multiply({0, 1 << (2 * u), 1 << (2 * v)},
                             {0, 2 << (2 * u), 2 << (2 * v)}))
    return rows


def pin_color_edge(n, rows, edge):
    u, v = edge
    values = [(1 << (2 * u), set()), (2 << (2 * u), set()),
              (1 << (2 * v), {0}), (2 << (2 * v), set())]
    variables = (1 << (2 * n)) - 1
    for bit, value in values:
        rows = [substitute(row, bit, value) for row in rows]
        variables ^= bit
    return rows, variables


def raw_color_count(n, edges):
    return sum(all(colors[u] != colors[v] for u, v in edges)
               for colors in product(range(3), repeat=n))


def verify():
    rng = Random(8681)
    for dim in range(1, 8):
        possible = [0, *(1 << v for v in range(dim)),
                    *((1 << v) | (1 << w) for v, w in combinations(range(dim), 2))]
        for _ in range(40):
            rows = [{term for term in possible if rng.randrange(4) == 0} for _ in range(4)]
            full = (1 << dim) - 1
            stats = Counter()
            expected = explicit_count(rows, full)
            assert hybrid(rows, full, stats) == expected
            for bits in (1, 2, 5):
                assert quadratic_count(rows, dim, Counter(), bits) == expected % (1 << bits)
            a = rows[0]
            assert gauss_sum(a, dim) == 2 * explicit_count([a], full) - (1 << dim)
    variables = (1 << 6) - 1
    a, b, u, v, w, t = (1 << i for i in range(6))
    rows = [{a | u | v, b | u | v}, {a | w | t, b | w | t}]
    assert common_cubic_divisor(rows, variables) == a | b
    assert not common_cubic_divisor([{a | b | u}, {v | w | t}], variables)
    dimension = 64
    rows = [{(1 << (2 * j)) | (1 << (2 * j + 1))} for j in range(6)]
    stats = Counter()
    expected = 3**6 * 2**52
    assert quadratic_count(rows, dimension, stats) == expected
    assert quadratic_count(rows, dimension, stats, 31) == 0


def xor_gate(x, y, output):
    return [tuple(-v if pattern >> index & 1 else v
                  for index, v in enumerate((x, y, output)))
            for pattern in range(8) if pattern.bit_count() & 1]


def long_divisor_case(support):
    next_variable = support + 1
    running = 1
    clauses = []
    for v in range(2, support + 1):
        clauses.extend(xor_gate(running, v, next_variable))
        running = next_variable
        next_variable += 1
    pair_count = support + 1
    for v in range(next_variable, next_variable + 2 * pair_count, 2):
        clauses.append((-running, -v, -(v + 1)))
    variables = next_variable + 2 * pair_count - 1
    return variables, clauses


def cases():
    rng = Random(74182)
    for n in (8, 10, 12):
        for family, widths, count in (
            ("sparse_2cnf", (2,), n // 2),
            ("dense_2cnf", (2,), 2 * n),
            ("mixed", (2, 2, 2, 3), n),
            ("three_cnf", (3,), n),
        ):
            for rep in range(3):
                clauses = [tuple(v if rng.randrange(2) else -v
                                 for v in rng.sample(range(1, n + 1), rng.choice(widths)))
                           for _ in range(count)]
                yield family, n, rep, clauses
        parity_clauses = xor_gate(1, 2, 3)
        parity_clauses.extend((-3, -v, -(v + 1)) for v in range(4, n, 2))
        yield "hidden_common_divisor", n, 0, parity_clauses
        clauses = [(1, 2), (1, -2), (-1, 2), (-1, -2)]
        yield "unsat_2cnf", n, 0, clauses
    for support in (4, 6, 8):
        variables, clauses = long_divisor_case(support)
        yield "long_divisor", variables, support, clauses
    for n in (5, 7, 9):
        for p in (.25, .55, .85):
            for rep in range(2):
                edges = [edge for edge in combinations(range(n), 2) if rng.random() < p]
                yield f"color_{p}", n, rep, edges


def main():
    verify()
    with Path(__file__).with_suffix(".csv").open("w", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(("family", "n", "rep", "constraints", "count", "nodes", "affine",
                         "max_quadratic_rank", "characters", "point_evaluations", "common_divisor",
                         "coordinate_nodes", "coordinate_seconds", "hybrid_seconds", "oracle_seconds"))
        for family, n, rep, data in cases():
            colored = family.startswith("color_")
            start = perf_counter()
            if family == "long_divisor":
                expected = (1 << (rep - 1)) * (4**(rep + 1) + 3**(rep + 1))
            else:
                expected = raw_color_count(n, data) if colored else raw_cnf_count(n, data)
            oracle_seconds = perf_counter() - start
            start = perf_counter()
            rows = color_rows(n, data) if colored else [violation(clause) for clause in data]
            size = 2 * n if colored else n
            variables = (1 << size) - 1
            symmetry = 1
            if colored and data:
                rows, variables = pin_color_edge(n, rows, data[0])
                symmetry = 6
            preparation = perf_counter() - start
            stats = Counter()
            result = symmetry * hybrid(rows, variables, stats)
            elapsed = perf_counter() - start
            coordinate_stats = Counter()
            start = perf_counter()
            coordinate = symmetry * hybrid(rows, variables, coordinate_stats, False)
            coordinate_seconds = preparation + perf_counter() - start
            assert result == coordinate == expected, (family, n, rep, result, coordinate, expected)
            writer.writerow((family, n, rep, len(data), result, stats["nodes"], stats["affine"],
                             stats["max_quadratic_rank"], stats["characters"],
                             stats["point_evaluations"], stats["common_divisor"], coordinate_stats["nodes"],
                             round(coordinate_seconds, 6), round(elapsed, 6), round(oracle_seconds, 6)))


if __name__ == "__main__":
    main()
