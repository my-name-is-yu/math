"""List and check orbit representatives for the minimum-word SAT partition.

Checks the actions on convolution by basis coefficients, invertibility, and the
finite code obstruction used at P6. Does not run or check the partition's SAT jobs.
"""

import argparse
from itertools import combinations, product

from symmetries import reverse, shift_polynomial


def require(condition, message):
    if not condition:
        raise ValueError(message)


def multiply(a, b):
    c = 0
    for i in range(a.bit_length()):
        if (a >> i) & 1:
            c ^= b << i
    return c


def orbits(n):
    covered = set()
    for a in range(1, 1 << n):
        if a in covered:
            continue
        orbit = {a}
        pending = [a]
        while pending:
            b = pending.pop()
            for image in (reverse(b, n), shift_polynomial(b, n)):
                if image not in orbit:
                    orbit.add(image)
                    pending.append(image)
        require(not covered.intersection(orbit), "overlapping orbits")
        covered.update(orbit)
        yield a, tuple(sorted(orbit))
    require(covered == set(range(1, 1 << n)), "missing nonzero input")


def check_symmetries(n):
    for transform in (reverse, shift_polynomial):
        for width in (n, 2*n-1):
            require(all(transform(transform(a, width), width) == a for a in range(1 << width)),
                    "action is not an involution")
        for i, j in product(range(n), repeat=2):
            require(multiply(transform(1 << i, n), transform(1 << j, n))
                    == transform(1 << (i+j), 2*n-1), "action does not preserve convolution")


def check_code():
    # A distance >= 7 binary [16,6] code would have a [9,5,>=4]
    # residual (padding when necessary). A parity check has nine nonzero
    # distinct columns in F2^4 and no three distinct columns summing to zero.
    checked = 0
    for support in combinations(range(1, 16), 9):
        columns = set(support)
        require(any(a ^ b in columns for a, b in combinations(support, 2)),
                "found a [9,5,4] parity check")
        checked += 1
    require(checked == 5005, "incomplete code enumeration")
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=range(2, 9), default=6, nargs="?")
    args = parser.parse_args()
    check_symmetries(args.n)
    if args.n == 6:
        print(f"checked {check_code()} nine-column parity checks")
    for rep, orbit in orbits(args.n):
        print(rep, len(orbit), *orbit)


if __name__ == "__main__":
    main()
