#!/usr/bin/env python3
"""Disprove universal high-rank loss under affine hyperplane restriction."""

from verify_pstar_histories import target_data, variable_tables
from verify_restrictions import combine_images


def main():
    variables, _, rational, _, _ = target_data()
    r0, r1, r_inf = rational
    high = (r0 ^ r1) & (r0 ^ r_inf)
    # The high gate is legal after generating the three rational products.
    # Probe both affine hyperplanes for every nonzero linear normal.
    small_inputs = variable_tables(9)
    one = (1 << 512) - 1
    nonvariable = [one ^ row for row in small_inputs]
    degree_four = sum(1 << mask for mask in range(512) if mask.bit_count() == 4)
    probes = 0
    for normal in range(1, 1024):
        pivot = normal.bit_length() - 1
        projected = small_inputs[:pivot] + [0] + small_inputs[pivot:]
        projected[pivot] = combine_images(normal ^ (1 << pivot), projected)
        for b in (0, 1):
            if b:
                projected[pivot] ^= one
            u = projected[0] & projected[5]
            v = combine_images(31, projected[:5]) & combine_images(31, projected[5:])
            w = projected[4] & projected[9]
            restricted = (u ^ v) & (u ^ w)
            for i, source in enumerate(nonvariable):
                restricted ^= (restricted & source) << (1 << i)
            assert restricted & degree_four, (normal, b)
            probes += 1
    assert high
    print(f"Reachable quartic retains degree four on all {probes:,} affine hyperplanes")


if __name__ == "__main__":
    main()
