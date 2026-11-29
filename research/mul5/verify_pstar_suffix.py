#!/usr/bin/env python3
"""Exhaust target-tight next gates above one reachable P* history."""

from verify_morse import matrix_rank, xor
from verify_restrictions import QuadraticSpace, combine_images, local_linears, span


def verify_suffix():
    space = QuadraticSpace(5)
    width = 1024
    variables = [sum((assignment >> i & 1) << assignment for assignment in range(width))
                 for i in range(10)]
    affine = [(1 << width) - 1, *variables]
    monomials = [variables[i] & variables[j] for i, j in space.pairs]
    targets = [combine_images(row, monomials) for row in space.targets]
    u, v, upper_u, upper_v = [combine_images(row, variables) for row in local_linears(5)[-1]]
    defect = u & upper_u
    high = variables[1] & defect

    # All seven gate wires below are legal from affine inputs and the first gate.
    # The extra five quadratic wires can be granted to the two-gate prefix for
    # this test, since they add only target directions modulo the same defect.
    wire = [*affine, defect, high, v & upper_v, (u ^ v) & (upper_u ^ upper_v),
            targets[0], xor(targets), targets[-1]]
    ambient = [*affine, *targets, defect, high]
    assert matrix_rank(wire) == len(wire) == 18
    assert matrix_rank(ambient) == len(ambient) == 22
    assert matrix_rank([*ambient, *wire]) == len(ambient)

    # Constants in either factor do not change the product modulo the old
    # wires. For fixed p every possible right factor lies in a linear image.
    # The rank drop from W to W+T in that image is the dimension of its
    # intersection with the missing target directions modulo W.
    factors = span(wire[1:])
    for p in factors:
        products = [p & q for q in wire[1:]]
        gain = matrix_rank([*wire, *products]) - len(wire)
        non_target_gain = matrix_rank([*ambient, *products]) - len(ambient)
        assert gain == non_target_gain
    print(f"P* fixed history: checked {len(factors):,} left factors, no target-tight gate")


if __name__ == "__main__":
    verify_suffix()
