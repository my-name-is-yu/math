"""Explicit ordinary-rank upper bounds over Q and sufficiently large prime fields.

For the listed degrees and fields, it checks every coefficient of the interpolated construction. The general parameter range is proved in FIELDS.md.
"""
from fractions import Fraction
from itertools import product
from math import prod

E0 = (0, 1)
E1 = (1, 0)
# Vector order here is (e1, e0); component lookup is explicit below.


class Field:
    def __init__(self, prime):
        self.prime = prime

    def scalar(self, value):
        return value % self.prime if self.prime else Fraction(value)

    def divide(self, numerator, denominator):
        if self.prime:
            return numerator * pow(denominator, -1, self.prime) % self.prime
        return Fraction(numerator, denominator)


def rank_two_sample(d, t, field):
    a, b = (d + 1) // 2, d // 2
    u = (field.scalar(t), field.scalar(1))
    v = (field.scalar(-t), field.scalar(1))
    return [
        (field.divide(1, t), (u,) * a + (E0,) * b),
        (field.divide(-1, t), (E0,) * a + (v,) * b),
    ]


def top_coefficient(d, field):
    a, b = (d + 1) // 2, d // 2
    first = (field.scalar(1), (E1,) * a + (E0,) * b)
    if a != b:
        return [first]
    return [first, (field.scalar((-1) ** (b + 1)), (E0,) * a + (E1,) * b)]


def scale(decomposition, weight, field):
    return [(field.scalar(weight * c), factors) for c, factors in decomposition]


def decomposition(degrees, prime=None):
    field = Field(prime)
    q = tuple((d - 1) // 2 for d in degrees)
    samples = 1 + sum(q)
    assert prime is None or prime >= samples
    # None denotes the coefficient of s^(samples-1), i.e. evaluation at infinity.
    finite = tuple(field.scalar(i) for i in range(1, samples))
    odd_indices = [i for i, d in enumerate(degrees) if d % 2]
    poles = dict(zip(odd_indices, finite))
    assert len(poles) == len(odd_indices)
    norm = field.scalar(prod((-pole) ** q[i] for i, pole in poles.items()))
    summands = []
    for sample in (None,) + finite:
        if sample is None:
            weight = field.divide(prod(-t for t in finite), norm)
        else:
            others = [t for t in finite if t != sample]
            weight = field.divide(prod(-t for t in others), norm * prod(sample - t for t in others))
        blocks = []
        for i, d in enumerate(degrees):
            if i not in poles:
                blocks.append(top_coefficient(d, field) if sample is None else rank_two_sample(d, sample, field))
            elif sample is None:
                blocks.append(rank_two_sample(d, 1, field))
            elif sample == poles[i]:
                blocks.append(scale(top_coefficient(d, field), sample ** q[i], field))
            else:
                delta = field.scalar(sample - poles[i])
                blocks.append(scale(rank_two_sample(d, field.divide(sample, delta), field), delta ** q[i], field))
        for terms in product(*blocks):
            coeff = field.scalar(weight * prod(c for c, _ in terms))
            modes = sum((f for _, f in terms), ())
            assert coeff
            summands.append((coeff, modes))
    return summands


def check(degrees, prime=None):
    field = Field(prime)
    terms = decomposition(degrees, prime)
    required = 2 ** (len(degrees) - 1) * (2 + sum(d - 2 for d in degrees))
    assert len(terms) == required, (degrees, prime, len(terms), required)
    stops = tuple(sum(degrees[:i]) for i in range(len(degrees) + 1))
    for bits in product((0, 1), repeat=sum(degrees)):
        expected = all(sum(bits[a:b]) == 1 for a, b in zip(stops, stops[1:]))
        actual = field.scalar(sum(c * prod(v[1 - bit] for v, bit in zip(modes, bits))
                                  for c, modes in terms))
        assert actual == expected, (degrees, prime, bits, expected, actual)
    print("Q" if prime is None else f"F{prime}", degrees, "terms", len(terms),
          "exact components", 2 ** sum(degrees))


if __name__ == "__main__":
    for degrees in ((2,), (3,), (5,), (3, 3), (3, 3, 3), (4, 5), (3, 4, 5), (3, 3, 3, 3)):
        check(degrees)
    for prime, degrees in ((2, (3,)), (3, (3, 3)), (3, (2, 5)),
                           (5, (3, 3, 3, 3)), (5, (4, 5))):
        check(degrees, prime)
