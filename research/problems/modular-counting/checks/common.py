"""Common helpers for the K2 correctness check (independent re-implementation).

Conventions (as in break-K2.md / pfaffian32.md):
  rows are 0..N-1; a partial matching M is a set of pairs (a, b) with a < b;
  I_ab(sigma) = [sigma(a) > sigma(b)];
  cr(M) = number of pairs of edges (a,b),(c,d) of M with a < c < b < d;
  eps(M) = (-1)^(cr(M) + sum_{(a,b) in M} (b - a - 1)).
Only the Python standard library is used.
"""
from itertools import permutations, combinations, product
from math import factorial
import random


# ---------------------------------------------------------------- permutations
def perm_sign(p):
    """Sign of a permutation given in one-line notation (inversion count)."""
    n = len(p)
    inv = 0
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv += 1
    return -1 if inv & 1 else 1


def all_perms_with_sign(n):
    return [(p, perm_sign(p)) for p in permutations(range(n))]


# ---------------------------------------------------------------- matchings
def partial_matchings(vertices):
    """All partial matchings on a sorted list of vertices; each is a tuple of (a,b), a<b."""
    vertices = list(vertices)
    if not vertices:
        return [()]
    v, rest = vertices[0], vertices[1:]
    out = list(partial_matchings(rest))          # v unmatched
    for i, w in enumerate(rest):
        rem = rest[:i] + rest[i + 1:]
        for m in partial_matchings(rem):
            out.append(((v, w),) + m)
    return out


def crosses(e, f):
    (a, b), (c, d) = e, f
    return (a < c < b < d) or (c < a < d < b)


def cr(M):
    return sum(1 for e, f in combinations(M, 2) if crosses(e, f))


def eps(M):
    return -1 if (cr(M) + sum(b - a - 1 for a, b in M)) & 1 else 1


# ---------------------------------------------------------------- crossing polynomial
def ind(c):
    return 1 if c else 0


def chi_poly(e, f):
    """The claimed crossing expression for a<b, c<d (break-K2.md section 1)."""
    (a, b), (c, d) = e, f
    return 1 - ind(b < c) - ind(d < a) - ind(a < c) * ind(d < b) - ind(c < a) * ind(b < d)


CHI_BRANCHES = [
    # (coefficient, list of comparisons (u,v) meaning [u < v]) in terms of
    # positional names 0=a,1=b,2=c,3=d ; product over the list, empty = 1
    (1, []),
    (-1, [(1, 2)]),            # [b<c]
    (-1, [(3, 0)]),            # [d<a]
    (-1, [(0, 2), (3, 1)]),    # [a<c][d<b]
    (-1, [(2, 0), (1, 3)]),    # [c<a][b<d]
]


def chi_by_branches(e, f):
    """Same expression evaluated as the explicit 5-term branch sum."""
    vals = (e[0], e[1], f[0], f[1])
    tot = 0
    for coef, comps in CHI_BRANCHES:
        term = coef
        for u, v in comps:
            term *= ind(vals[u] < vals[v])
        tot += term
    return tot


# ---------------------------------------------------------------- integer matrices
def per_brute(A):
    n = len(A)
    tot = 0
    for p in permutations(range(n)):
        prod_ = 1
        for i in range(n):
            prod_ *= A[i][p[i]]
            if prod_ == 0:
                break
        tot += prod_
    return tot


def det_bareiss(M):
    """Exact integer determinant (Bareiss fraction-free elimination)."""
    n = len(M)
    if n == 0:
        return 1
    A = [list(r) for r in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def det_leibniz(M):
    n = len(M)
    tot = 0
    for p in permutations(range(n)):
        t = perm_sign(p)
        for i in range(n):
            t *= M[i][p[i]]
            if t == 0:
                break
        tot += t
    return tot


def rank_f2(A):
    rows = [sum(((x & 1) << j) for j, x in enumerate(r)) for r in A]
    rank = 0
    n = len(A[0]) if A else 0
    for col in range(n):
        piv = None
        for i in range(rank, len(rows)):
            if (rows[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and (rows[i] >> col) & 1:
                rows[i] ^= rows[rank]
        rank += 1
    return rank


def inv_odd(a, m):
    return pow(a, -1, m)


def inverse_mod_2pow(B, P):
    """Return (U, detB mod P) with U*B = B*U = I mod P, P a power of two.
    Requires det B odd. Gaussian elimination with odd pivots."""
    n = len(B)
    A = [[B[i][j] % P for j in range(n)] + [1 if i == j else 0 for j in range(n)]
         for i in range(n)]
    det = 1
    for col in range(n):
        piv = None
        for i in range(col, n):
            if A[i][col] & 1:
                piv = i
                break
        if piv is None:
            raise ValueError("det B is even")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det = det * pv % P
        ipv = inv_odd(pv, P)
        A[col] = [x * ipv % P for x in A[col]]
        for i in range(n):
            if i != col and A[i][col]:
                f = A[i][col]
                A[i] = [(x - f * y) % P for x, y in zip(A[i], A[col])]
    U = [row[n:] for row in A]
    return U, det % P


def matmul_mod(X, Y, P):
    n, m, k = len(X), len(Y), len(Y[0])
    return [[sum(X[i][l] * Y[l][j] for l in range(m)) % P for j in range(k)] for i in range(n)]


def v2(n):
    if n == 0:
        return 10 ** 9
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


# ---------------------------------------------------------------- column repair (explicit48)
def repair_branches(A):
    """Column repair as described in explicit48.md / break-K2.md section 1.

    Pick a maximal F2-independent set of columns R (greedy left to right), extend the
    F2-span of R by standard unit vectors u_1..u_d to a basis of F2^N, pair each
    dependent column j with one of the u's, write c_j = (c_j + u_j) - u_j and expand
    by column multilinearity. Returns list of (sign, B) with per(A) = sum sign*per(B).
    Each B has odd determinant (checked by the caller)."""
    n = len(A)
    cols = [[A[i][j] for i in range(n)] for j in range(n)]

    def vec_bits(c):
        return sum(((x & 1) << i) for i, x in enumerate(c))

    basis = []          # list of (pivot_bit, reduced vector) for F2 elimination

    def reduce(v):
        for pb, bv in basis:
            if (v >> pb) & 1:
                v ^= bv
        return v

    def add(v):
        v = reduce(v)
        if v == 0:
            return False
        pb = v.bit_length() - 1
        # keep basis reduced with respect to new pivot
        for k, (qb, qv) in enumerate(basis):
            if (qv >> pb) & 1:
                basis[k] = (qb, qv ^ v)
        basis.append((pb, v))
        return True

    indep, dep = [], []
    for j in range(n):
        if add(vec_bits(cols[j])):
            indep.append(j)
        else:
            dep.append(j)
    units = []
    for i in range(n):
        if len(units) == len(dep):
            break
        if add(1 << i):
            units.append(i)
    assert len(units) == len(dep)
    branches = []
    for choice in product((0, 1), repeat=len(dep)):
        sign = 1
        newcols = [list(c) for c in cols]
        for (j, u, ch) in zip(dep, units, choice):
            if ch == 0:
                newcols[j] = [cols[j][i] + (1 if i == u else 0) for i in range(n)]
            else:
                newcols[j] = [1 if i == u else 0 for i in range(n)]
                sign = -sign
        B = [[newcols[j][i] for j in range(n)] for i in range(n)]
        branches.append((sign, B))
    return branches


# ---------------------------------------------------------------- labeled graphs
def labeled_graphs(t, smax):
    """All simple graphs on vertex set range(t) with at most smax edges (edge lists)."""
    allpairs = list(combinations(range(t), 2))
    out = []
    for s in range(0, min(smax, len(allpairs)) + 1):
        for E in combinations(allpairs, s):
            out.append(E)
    return out


# ---------------------------------------------------------------- adversarial matrices
def random_matrix(n, lo, hi, rng):
    return [[rng.randint(lo, hi) for _ in range(n)] for _ in range(n)]


def matrix_with_f2_corank(n, d, rng, big=False):
    """Random integer matrix whose reduction mod 2 has rank exactly n-d."""
    while True:
        r = n - d
        # mod-2 part: X (n x r) * Y (r x n) over F2, then random even perturbation
        X = [[rng.randint(0, 1) for _ in range(r)] for _ in range(n)]
        Y = [[rng.randint(0, 1) for _ in range(n)] for _ in range(r)]
        M2 = [[sum(X[i][k] * Y[k][j] for k in range(r)) % 2 for j in range(n)] for i in range(n)]
        if rank_f2(M2) != r:
            continue
        span = 40 if big else 3
        A = [[M2[i][j] + 2 * rng.randint(-span, span) for j in range(n)] for i in range(n)]
        assert rank_f2(A) == r
        return A


def adversarial_family(n, rng, count_random=3):
    """Named adversarial inputs of size n."""
    fam = []
    fam.append(("all-ones", [[1] * n for _ in range(n)]))
    fam.append(("identity", [[1 if i == j else 0 for j in range(n)] for i in range(n)]))
    p = list(range(n))
    rng.shuffle(p)
    fam.append(("perm-matrix", [[1 if p[i] == j else 0 for j in range(n)] for i in range(n)]))
    fam.append(("diag-mixed", [[(rng.choice([-7, -3, 1, 5, 9]) if i == j else 0) for j in range(n)]
                               for i in range(n)]))
    fam.append(("all-even", [[2 * rng.randint(-5, 5) for _ in range(n)] for _ in range(n)]))
    fam.append(("2*identity", [[2 if i == j else 0 for j in range(n)] for i in range(n)]))
    Z = random_matrix(n, -9, 9, rng)
    Z[rng.randrange(n)] = [0] * n
    fam.append(("zero-row", Z))
    Z = random_matrix(n, -9, 9, rng)
    c = rng.randrange(n)
    for i in range(n):
        Z[i][c] = 0
    fam.append(("zero-col", Z))
    if n >= 2:
        Z = random_matrix(n, -9, 9, rng)
        i, j = rng.sample(range(n), 2)
        Z[j] = list(Z[i])
        fam.append(("dup-row", Z))
        Z = random_matrix(n, -9, 9, rng)
        i, j = rng.sample(range(n), 2)
        for r in range(n):
            Z[r][j] = Z[r][i]
        fam.append(("dup-col", Z))
    fam.append(("large+-", [[rng.choice([-1, 1]) * rng.randint(10 ** 6, 10 ** 12) for _ in range(n)]
                            for _ in range(n)]))
    for d in range(0, n + 1):
        fam.append((f"corank{d}", matrix_with_f2_corank(n, d, rng)))
        fam.append((f"corank{d}-big", matrix_with_f2_corank(n, d, rng, big=True)))
    for k in range(count_random):
        fam.append((f"rand{k}", random_matrix(n, -20, 20, rng)))
    return fam
