"""A3 exact counts for codimension-two forbidden flats and cubic CNF cosets."""

from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from random import Random

from wave5_frobtransfer import gauss_sum, multiply, substitute

spec = spec_from_file_location("a3_code", Path(__file__).with_name("explore3-code.py"))
code = module_from_spec(spec)
spec.loader.exec_module(code)


def affine_elimination(rows):
    """Equations are (linear mask, right-hand bit). Return triangular pivots."""
    pivots = {}
    for mask, rhs in rows:
        while mask:
            pivot = 1 << (mask.bit_length() - 1)
            if pivot not in pivots:
                pivots[pivot] = (mask ^ pivot, rhs)
                break
            expr, bit = pivots[pivot]
            mask ^= expr | pivot
            rhs ^= bit
        else:
            if rhs:
                return None
    return pivots


def restrict_rows(rows, pivots):
    for mask, rhs in rows:
        for pivot in sorted(pivots, reverse=True):
            if mask & pivot:
                expr, bit = pivots[pivot]
                mask ^= expr | pivot
                rhs ^= bit
        yield mask, rhs


def affine_anf(mask, constant):
    terms = {1 << i for i in range(mask.bit_length()) if (mask >> i) & 1}
    if constant:
        terms.add(0)
    return terms


def flat_indicator(rows):
    poly = {0}
    for mask, rhs in rows:
        poly = multiply(poly, affine_anf(mask, 1 ^ rhs))
    return poly


def canonical_flat(rows):
    pivots = affine_elimination(rows)
    if pivots is None:
        return [(0, 1)]
    return [(pivot | expr, rhs) for pivot, (expr, rhs) in pivots.items()]


def affine_gauss(n, rows, phase):
    pivots = affine_elimination(rows)
    if pivots is None:
        return 0
    for pivot in sorted(pivots, reverse=True):
        mask, rhs = pivots[pivot]
        phase = substitute(phase, pivot, affine_anf(mask, rhs))
    return gauss_sum(phase, n - len(pivots))


def count_flats(n, ambient, forbidden, phase, dictionary):
    """Return signed count and number of A3 oracle terms consumed."""
    forbidden = [canonical_flat(rows) for rows in forbidden]
    if any(len(rows) > 2 for rows in forbidden):
        raise ValueError("The terminal supports forbidden flats of codimension at most two")
    indicators = [flat_indicator(rows) for rows in forbidden]
    value = Fraction(0)
    terms = 0
    for coefficient, restriction in code.restrictions(len(forbidden), dictionary):
        equations = list(ambient)
        joint_phase = set(phase)
        for rows, indicator, factor in zip(forbidden, indicators, restriction, strict=True):
            if factor == code.D:
                equations.extend(rows)
            elif factor == code.V[1]:
                joint_phase ^= indicator
        value += coefficient * affine_gauss(n, equations, joint_phase)
        terms += 1
    assert value.denominator == 1
    return value.numerator, terms


def simplify_coset(rows, forbidden):
    """Restrict to the coset and enforce rank-one complements as equations."""
    while True:
        pivots = affine_elimination(rows)
        if pivots is None:
            return None
        residual = []
        forced = []
        for flat in forbidden:
            reduced = canonical_flat(restrict_rows(flat, pivots))
            if reduced == [(0, 1)]:
                continue
            if not reduced:
                return None
            if len(reduced) == 1:
                mask, rhs = reduced[0]
                forced.append((mask, rhs ^ 1))
            else:
                residual.append(reduced)
        if not forced:
            return rows, residual
        rows += forced


def count_cosets(n, ambient, forbidden, form_masks, phase, dictionary):
    """Each consistent supplied coset must reduce all live flats to codimension two."""
    homogeneous = affine_elimination((mask, 0) for mask in form_masks)
    if len(homogeneous) != len(form_masks):
        raise ValueError("Coset forms must be independent")
    value = terms = 0
    active_histogram = Counter()
    for coset in range(1 << len(form_masks)):
        rows = list(ambient) + [(mask, (coset >> i) & 1) for i, mask in enumerate(form_masks)]
        simplified = simplify_coset(rows, forbidden)
        if simplified is None:
            continue
        rows, residual = simplified
        count, queries = count_flats(n, rows, residual, phase, dictionary)
        value += count
        terms += queries
        active_histogram[len(residual)] += 1
    return value, terms, active_histogram


def satisfies(rows, point):
    return all((point & mask).bit_count() % 2 == rhs for mask, rhs in rows)


def brute(n, ambient, forbidden, phase):
    return sum(
        (-1) ** sum((term & point) == term for term in phase)
        for point in range(1 << n)
        if satisfies(ambient, point) and not any(satisfies(flat, point) for flat in forbidden)
    )


def random_rows(n, count, rng):
    return [(rng.randrange(1 << n), rng.randrange(2)) for _ in range(count)]


def random_phase(n, rng):
    bits = [1 << i for i in range(n)]
    pool = [0, *bits, *(x | y for x, y in combinations(bits, 2))]
    return {term for term in pool if rng.randrange(2)}


def main():
    rng = Random(84211)
    costs, dictionary = code.plans(10)
    direct_cases = coset_cases = 0
    total_terms = 0
    for n in range(1, 9):
        for index in range(25):
            ambient = random_rows(n, rng.randrange(4), rng)
            forbidden = [random_rows(n, rng.randrange(3), rng) for _ in range(index % 10)]
            forbidden = [rows + rows for rows in forbidden]
            phase = random_phase(n, rng)
            for sign in (set(), phase):
                count, terms = count_flats(n, ambient, forbidden, sign, dictionary)
                assert count == brute(n, ambient, forbidden, sign)
                assert terms == costs[len(forbidden)]
                direct_cases += 1
    for n in range(3, 9):
        for index in range(25):
            ambient = random_rows(n, rng.randrange(3), rng)
            # Every cubic span meets H in a pair parity, without H containing
            # a coordinate form. This exercises actual affine substitution.
            h = rng.randrange(1, n)
            forms = [(1 << i) | (1 << (i + 1)) for i in range(h)]
            clauses = []
            for _ in range(index % 10):
                first = rng.randrange(h)
                pair = {first, first + 1}
                third = rng.choice([i for i in range(n) if i not in pair])
                clauses.append([(1 << i, rng.randrange(2)) for i in sorted(pair | {third})])
            phase = random_phase(n, rng)
            for sign in (set(), phase):
                count, terms, active = count_cosets(n, ambient, clauses, forms, sign, dictionary)
                assert count == brute(n, ambient, clauses, sign)
                assert terms == sum(costs[m] * count for m, count in active.items())
                total_terms += terms
                coset_cases += 1
    print(f"{direct_cases} dense affine-flat fixtures and {coset_cases} CNF+XOR coset fixtures matched.")
    print(f"Checked {total_terms} coset oracle terms; A3 terms m=0..10: {costs}")


if __name__ == "__main__":
    main()
