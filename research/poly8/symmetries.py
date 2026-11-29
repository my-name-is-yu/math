"""Check orbits under input exchange, reversal, and x -> x + 1."""

import argparse
from functools import cache

from verify import coefficient_errors, read_terms
from verify_extensions import bit_vector, rank_one


@cache
def powers_at_one(width):
    return tuple(sum(1 << i for i in range(j+1) if i & j == i) for j in range(width))


@cache
def reverse(value, width):
    return sum(((value >> i) & 1) << (width-1-i) for i in range(width))


@cache
def shift_form(value, width):
    return sum(((value & power).bit_count() & 1) << j
               for j, power in enumerate(powers_at_one(width)))


@cache
def shift_polynomial(value, width):
    result = 0
    for j, power in enumerate(powers_at_one(width)):
        if (value >> j) & 1:
            result ^= power
    return result


def orbit(n, scheme):
    start = tuple(sorted(scheme))
    seen = {start}
    pending = [start]
    while pending:
        current = pending.pop()
        variants = (
            [(b, a, c) for a, b, c in current],
            [(reverse(a, n), reverse(b, n), reverse(c, 2*n-1)) for a, b, c in current],
            [(shift_form(a, n), shift_form(b, n), shift_polynomial(c, 2*n-1))
             for a, b, c in current],
        )
        for variant in variants:
            key = tuple(sorted(variant))
            if key not in seen:
                seen.add(key)
                pending.append(key)
    return seen


def verify_orbit(n, schemes):
    from crt_seed import bits
    for scheme in schemes:
        rows = [(bits(a, n), bits(b, n), bits(c, 2*n-1)) for a, b, c in scheme]
        if coefficient_errors(n, rows):
            raise ValueError("invalid symmetry image")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first")
    parser.add_argument("second")
    args = parser.parse_args()
    from extensions2 import direction_basis

    n, first = read_terms(args.first)
    other, second = read_terms(args.second)
    if n != other:
        parser.error("schemes must have the same input size")
    first_orbit = orbit(n, (tuple(map(bit_vector, row)) for row in first))
    second_orbit = orbit(n, (tuple(map(bit_vector, row)) for row in second))
    verify_orbit(n, first_orbit | second_orbit)
    spans_first = {direction_basis(rank_one(a, b, n) for a, b, _ in scheme)
                   for scheme in first_orbit}
    spans_second = {direction_basis(rank_one(a, b, n) for a, b, _ in scheme)
                    for scheme in second_orbit}
    print(f"schemes={len(first_orbit)},{len(second_orbit)} "
          f"span_orbits={len(spans_first)},{len(spans_second)} "
          f"common_spans={len(spans_first & spans_second)}")


if __name__ == "__main__":
    main()
