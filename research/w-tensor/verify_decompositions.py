"""Check separated-mode decompositions with rational arithmetic.

It verifies the three explicit constructions and leaves minimality to the lower-bound proofs.
"""

from fractions import Fraction
from itertools import product
from math import prod

Q = Fraction
E0 = (Q(1), Q(0))
E1 = (Q(0), Q(1))
B = [(Q(1), (E1, E1, E1))]
B_PRIME = [(Q(1), (E1, E1, E0))]
IDENTITY = [(Q(1), (v, v)) for v in (E0, E1)]


def tensor_product(*decompositions):
    return [
        (prod(weight for weight, _ in terms), sum((modes for _, modes in terms), ()))
        for terms in product(*decompositions)
    ]


def scale(weight, decomposition):
    return [(weight * old_weight, modes) for old_weight, modes in decomposition]


def f_square(s):
    """Return W + s² B as two terms."""
    s = Q(s)
    plus, minus = (Q(1), s), (Q(1), -s)
    return [(1 / (2 * s), (plus,) * 3), (-1 / (2 * s), (minus,) * 3)]


def f_prime(t):
    """Return W + t B' as two rational terms, with B' = e1⊗e1⊗e0."""
    t = Q(t)
    v = (Q(1), t)
    return [(1 / t, (v, v, E0)), (Q(1), (E0, E0, (-1 / t, Q(1))))]


def w_pair():
    return (
        tensor_product(f_square(1), f_square(1))
        + scale(-1, tensor_product(B, f_square(Q(3, 5))))
        + scale(-1, tensor_product(f_square(Q(4, 5)), B))
    )


def w_triple():
    """Chen–Friedland (17), taking all B_i = B', y = 2 and z = 3."""
    y, z = Q(2), Q(3)
    x = f_prime(-1)
    first_correction = f_prime((1 / y - 1 / z) / (1 - 1 / y))
    second_correction = f_prime((y - z) / (1 - y))
    return (
        tensor_product(x, f_prime(y - 1), f_prime(1 / y - 1))
        + tensor_product(B_PRIME, f_prime(z - 1), f_prime(1 / z - 1))
        + scale(1 - 1 / y, tensor_product(first_correction, x, B_PRIME))
        + scale(1 - y, tensor_product(second_correction, B_PRIME, x))
    )


def expected(bits, copies, identity):
    if identity and bits[0] != bits[1]:
        return 0
    offset = 2 * identity
    return int(all(sum(bits[i : i + 3]) == 1 for i in range(offset, offset + 3 * copies, 3)))


def verify(name, decomposition, terms, copies, identity=False):
    mode_count = 3 * copies + 2 * identity
    assert len(decomposition) == terms
    assert all(
        weight and len(modes) == mode_count and all(len(v) == 2 and any(v) for v in modes)
        for weight, modes in decomposition
    )
    for bits in product(range(2), repeat=mode_count):
        actual = sum(
            weight * prod(v[b] for v, b in zip(modes, bits))
            for weight, modes in decomposition
        )
        target = expected(bits, copies, identity)
        assert actual == target, (name, bits, actual, target)
    print(f"{name}: {terms} terms, {2**mode_count} exact components ({mode_count} modes)")


if __name__ == "__main__":
    pair = w_pair()
    verify("W^⊗2", pair, 8, 2)
    verify("I₂ ⊗ W^⊗2", tensor_product(IDENTITY, pair), 16, 2, identity=True)
    verify("W^⊗3", w_triple(), 20, 3)
