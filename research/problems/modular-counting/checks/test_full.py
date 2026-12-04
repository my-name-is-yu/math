#!/usr/bin/env python3
"""Compare the numerators Num_{t,a} computed in two ways, per sample z:
  'distinct': labeled chord sequences with distinct endpoints, strict crossing indicator,
              Pf(V[x,x]) via sorted-subset Pfaffian and sorting sign
  'full'    : ALL assignments l_i<r_i (repeated endpoints allowed), 5-term crossing
              expansion (function of x), Pf(V[x,x]) as explicit sum over pair partitions.
Equality checks the claims: repeated endpoints contribute 0, and any function of x that
agrees with the crossing indicator on distinct endpoints may be used.
Also checks the extension-sum identity E(X) = (-1)^a P Pf(B^{-1}[x,x]) prod B directly.
"""
import random, sys, json
from fractions import Fraction
import ref_haf as R

def ext_sum_direct(B, chords, N):
    """sum over perfect matchings mu containing all chords of sgn(mu) prod_{e in mu} B_e"""
    tot = 0
    used = set(v for c in chords for v in c)
    rest = [v for v in range(N) if v not in used]
    for m in R.perfect_matchings(rest):
        mu = sorted(list(chords) + m)
        sg = R.perm_sign([v for e in mu for v in e])
        p = sg
        for (i, j) in mu:
            p *= B[i][j]
        tot += p
    return tot

def check_identity(rng, trials=300):
    bad = 0
    count = 0
    for _ in range(trials):
        N = rng.choice([2, 4, 6, 8])
        A = R.sym(N, lambda i, j: rng.randint(-4, 4))
        z = rng.randint(0, N)
        B = R.build_B(A, z)
        P = R.pf_full(B)
        if P == 0:
            continue
        Binv = R.mat_inv_frac(B)
        n = N // 2
        a = rng.randint(1, n)
        verts = rng.sample(range(N), 2 * a)
        chords = [tuple(sorted(verts[2 * i:2 * i + 2])) for i in range(a)]
        rng.shuffle(chords)
        x = [v for c in chords for v in c]
        sub = [[Binv[p][q] for q in x] for p in x]
        rhs = (-1) ** a * P * R.pf_full(sub)
        for (l, r) in chords:
            rhs *= B[l][r]
        lhs = ext_sum_direct(B, chords, N)
        count += 1
        if lhs != rhs:
            bad += 1
            print('IDENTITY FAIL', N, z, chords, lhs, rhs)
    return count, bad

def compare_modes(A, Kmax, amax=None):
    N = len(A)
    n = N // 2
    out = []
    for z in range(0, 2 * n + 1):
        B = R.build_B(A, z)
        P = R.pf_full(B)
        if P == 0:
            continue
        Binv = R.mat_inv_frac(B)
        V = [[int(P * Binv[i][j]) for j in range(N)] for i in range(N)]
        d = R.numerators(B, V, N, Kmax, 'distinct')
        f = R.numerators(B, V, N, Kmax, 'full')
        if amax is not None:
            d = {k: v for k, v in d.items() if k[1] <= amax}
            f = {k: v for k, v in f.items() if k[1] <= amax}
        d = {k: v for k, v in d.items() if v}
        f = {k: v for k, v in f.items() if v}
        out.append((z, d == f, len(d)))
        if d != f:
            print('MODE MISMATCH', z, d, f)
    return out

def zero_check(rng, trials=2000):
    """explicit pair-partition Pf of V[x,x] with a repeated endpoint is exactly 0"""
    nz = 0
    for _ in range(trials):
        N = rng.choice([4, 6, 8])
        V = [[0] * N for _ in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                V[i][j] = rng.randint(-50, 50)
                V[j][i] = -V[i][j]
        a = rng.randint(2, 4)
        x = [rng.randrange(N) for _ in range(2 * a)]
        if len(set(x)) == len(x):
            p, q = rng.sample(range(2 * a), 2)
            x[q] = x[p]
        s = 0
        for sg, pr in R.pair_partitions(list(range(2 * a))):
            t = sg
            for (p, q) in pr:
                t *= V[x[p]][x[q]]
            s += t
        if s != 0:
            nz += 1
    return trials, nz

if __name__ == '__main__':
    rng = random.Random(7)
    res = {}
    res['identity'] = check_identity(rng)
    res['zero_repeated'] = zero_check(rng)
    mm = []
    for N in (2, 4, 6):
        for rep in range(4):
            A = R.sym(N, lambda i, j: rng.randint(-3, 5))
            mm += compare_modes(A, 8)
        mm += compare_modes(R.sym(N, lambda i, j: 1), 8)
    res['modes_N<=6_samples'] = (len(mm), sum(1 for x in mm if not x[1]))
    # N=8: compare all a<=4 for complete graph and one random matrix (slow: 28^4 assignments)
    if len(sys.argv) > 1 and sys.argv[1] == 'big':
        mm8 = []
        for A in (R.sym(8, lambda i, j: 1), R.sym(8, lambda i, j: rng.randint(-2, 3))):
            mm8 += compare_modes(A, 7)
        res['modes_N8_samples'] = (len(mm8), sum(1 for x in mm8 if not x[1]))
    print(json.dumps(res))
    if any(count == 0 or mismatches for count, mismatches in res.values()):
        sys.exit("Empty sample or failed modular counting identity")
