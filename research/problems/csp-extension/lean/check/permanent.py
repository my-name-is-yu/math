"""Independent exact checks of the inversion sum and prescribed-cell minor.

Run with Python 3. Vectors are coefficients in Z[z]/(z^(N+1)); the oracle
is direct permutation enumeration. No floating point or solver dependency.
"""
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def perms(n):
    for p in permutations(range(n)):
        inv = frozenset((i, j) for i, j in combinations(range(n), 2) if p[i] > p[j])
        yield p, (-1) ** len(inv), inv


def subsets(s):
    for size in range(len(s) + 1):
        yield from map(frozenset, combinations(sorted(s), size))


class Ring:
    def __init__(self, n):
        self.n = n
        self.zero = (0,) * (n + 1)
        self.one = (1,) + (0,) * n

    def add(self, l, r):
        return tuple(x + y for x, y in zip(l, r))

    def scale(self, value, c):
        return tuple(c * x for x in value)

    def mul(self, l, r):
        return tuple(sum(l[i] * r[j-i] for i in range(j+1)) for j in range(self.n+1))

    def product(self, entries):
        val = self.one
        for e in entries:
            val = self.mul(val, e)
        return val

    def det(self, m):
        val = self.zero
        for p, sign, _ in perms(len(m)):
            val = self.add(val, self.scale(self.product(m[i][j] for i, j in enumerate(p)), sign))
        return val


def check(a):
    n = len(a)
    r = Ring(n)
    base = [[tuple(int(j == i) if d == 0 else a[i][j] if d == 1 else 0
                   for d in range(n + 1)) for j in range(n)] for i in range(n)]
    eye = [[int(i == j) for j in range(n)] for i in range(n)]
    powers = [eye]
    for _ in range(n):
        prev = powers[-1]
        powers.append([[-sum(prev[i][t] * a[t][j] for t in range(n))
                        for j in range(n)] for i in range(n)])
    u = [[tuple(p[i][j] for p in powers) for j in range(n)] for i in range(n)]
    det = r.det(base)
    weights = {p: r.product(base[i][j] for i, j in enumerate(p)) for p, _, _ in perms(n)}
    direct = sum(prod(a[i][j] for i, j in enumerate(p)) for p, _, _ in perms(n))
    layers = [r.zero] * (n * (n - 1) // 2 + 1)
    for p, sign, inv in perms(n):
        for subset in subsets(inv):
            t = len(subset)
            layers[t] = r.add(layers[t], r.scale(weights[p], sign * (-2) ** t))
    assert sum(layer[n] for layer in layers) == direct
    for k in range(4):
        assert (sum(layer[n] for layer in layers[:k]) - direct) % (2**k) == 0

        step = 2 * factorial(n) * factorial(2*k)
        divisor = factorial(2*k) * factorial(n) * step**n
        modulus = divisor * 2**k
        numerator = 0
        for i in range(n+1):
            z = step*i
            assert pow(z, n+1+k, modulus) == 0
            value = sum(
                sign * prod(int(r == c) + z*a[r][c] for r, c in enumerate(p))
                * sum((-2)**len(f) for f in subsets(inv) if len(f) < k)
                for p, sign, inv in perms(n)
            )
            numerator += factorial(2*k) * (-1)**(n-i) * comb(n, i) * value
        assert (numerator % modulus) // divisor == direct % 2**k

    cases = 0
    for size in range(n + 1):
        for x in permutations(range(n), size):
            for y in product(range(n), repeat=size):
                constrained = r.zero
                for p, sign, _ in perms(n):
                    if all(p[i] == j for i, j in zip(x, y)):
                        constrained = r.add(constrained, r.scale(weights[p], sign))
                minor = r.det([[u[j][i] for i in x] for j in y])
                rhs = r.product([det, *(base[i][j] for i, j in zip(x, y)), minor])
                assert constrained == rhs, (a, x, y)
                cases += 1
        # Repeated prescribed rows are zero only on the extended minor side.
        if 2 <= size and n:
            repeated = (0,) * size
            for y in permutations(range(n), size):
                assert r.det([[u[j][i] for i in repeated] for j in y]) == r.zero
                cases += 1
    return cases


def main():
    total = 0
    inputs = 0
    for n in range(5):
        samples = {tuple(tuple((i+1)*(j+2)%5-2 for j in range(n)) for i in range(n)),
                   tuple(tuple(int(i == j) - int(i+1 == j) for j in range(n)) for i in range(n))}
        for a in sorted(samples):
            total += check(a)
            inputs += 1
    print(f'{inputs} matrices, {inputs*4} modular layer and interpolation checks, {total} prescribed-cell checks, 0 mismatches')


if __name__ == '__main__':
    main()
