"""Exact checks for the small follow-up examples not covered by the Gram audits.

It verifies the listed rational coefficient examples. General field and rank claims are in the notes.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod

from verify_decompositions import B_PRIME, E0, E1, f_prime, scale, tensor_product, verify


def check_minimal_family():
    for parameter in (Q(-1, 2), Q(1, 3), Q(3, 2)):
        terms = (
            tensor_product(f_prime(1), f_prime(1))
            + scale(-1, tensor_product(B_PRIME, f_prime(1 - parameter)))
            + scale(-1, tensor_product(f_prime(parameter), B_PRIME))
        )
        verify(f"W pair at t={parameter}", terms, 8, 2)
        slopes = {None: 0}
        for _, factors in terms:
            x, y = factors[0]
            slope = y / x if x else None
            slopes[slope] = slopes.get(slope, 0) + 1
        assert slopes == {Q(0): 3, None: 2, Q(1): 2, parameter: 1}


def check_perturbed_dicke():
    s, t = Q(2), Q(3)
    first = t**2 / (s**2 * (t**2 - s**2))
    second = -s**2 / (t**2 * (t**2 - s**2))
    vacuum = 1 / s**2 + 1 / t**2
    shifts = tuple(map(Q, (1, -2, 3, 0, 2)))
    terms = [
        (weight / 2, tuple((1 + sign * z * gamma, sign * z) for gamma in shifts))
        for z, weight in ((s, first), (t, second))
        for sign in (1, -1)
    ]
    for bits in product(range(2), repeat=5):
        actual = sum(weight * prod(v[b] for v, b in zip(vectors, bits))
                     for weight, vectors in terms)
        # Expand the specified shear independently on the target basis.
        target = sum(
            prod((E0 if i not in excited else (shifts[i], E1[1]))[b]
                 for i, b in enumerate(bits))
            for excited in ({i, j} for i in range(5) for j in range(i + 1, 5))
        )
        assert actual == target + (vacuum if not any(bits) else 0), bits
    print("Perturbed D(5,2): four terms, all 32 rational coefficients checked")


if __name__ == "__main__":
    check_minimal_family()
    check_perturbed_dicke()
