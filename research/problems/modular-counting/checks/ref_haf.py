#!/usr/bin/env python3
"""Independent reference implementation of the truncated hafnian formula (K3 claim).

Written from the text of break-K3.md section 1 only (not from the claimant's code).
No fast contraction: every labeled configuration is enumerated.

    haf(A) mod 2^K  via
      B = J + z A^-,  P = Pf(B),  V = P * B^{-1}  (integer)
      S_{t,a} = (-1)^a * Num_{t,a} / (a! P^{a-1})          (exact division, checked)
      Num_{t,a} = sum_{labeled D on [a], t edges, no isolated vertex}
                  sum_{x=(l_1,r_1,...,l_a,r_a)} [D-edges cross] prod B_{l_i r_i} Pf(V[x,x])
      F_K(z) = P + sum_{1<=t<K} (-2)^t sum_a S_{t,a}
      answer = leading coeff of F_K (Lagrange on n+1 nonsingular z in 0..2n), mod 2^K.

Modes for the x-sum:
  'distinct' : x over labeled chord sequences with pairwise distinct endpoints (Pf by subset DP)
  'full'     : x over ALL assignments l_i<r_i (overlaps allowed), Pf(V[x,x]) by explicit
               pair-partition expansion, crossing by the 5-term formula
               1-[b<c]-[d<a]-[a<c][d<b]-[c<a][b<d]   (a function of x only)
Mutations (deliberately wrong variants) are selected with mut=...
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial
import random, sys, json

# ---------------------------------------------------------------- basic objects

def perfect_matchings(verts):
    if not verts:
        yield []
        return
    v0 = verts[0]
    for k in range(1, len(verts)):
        rest = verts[1:k] + verts[k+1:]
        for m in perfect_matchings(rest):
            yield [(v0, verts[k])] + m

def crossing_number(mu):
    c = 0
    for (a, b), (cc, d) in combinations(mu, 2):
        if a < cc < b < d or cc < a < d < b:
            c += 1
    return c

def haf_brute(A):
    N = len(A)
    if N % 2:
        return 0
    s = 0
    for mu in perfect_matchings(list(range(N))):
        p = 1
        for (i, j) in mu:
            p *= A[i][j]
        s += p
    return s

def per_brute(M):
    n = len(M)
    s = 0
    for p in permutations(range(n)):
        t = 1
        for i in range(n):
            t *= M[i][p[i]]
        s += t
    return s

def pf_subsets(M, N):
    """Pf(M[S,S]) for every bitmask S (sorted order). Exact (ints or Fractions)."""
    pf = {0: 1}
    order = sorted(range(1 << N), key=lambda s: bin(s).count('1'))
    for S in order:
        if S == 0 or bin(S).count('1') % 2:
            continue
        elems = [i for i in range(N) if S >> i & 1]
        i0 = elems[0]
        tot = 0
        for pos in range(1, len(elems)):
            j = elems[pos]
            sign = -1 if (pos - 1) % 2 else 1
            tot += sign * M[i0][j] * pf[S & ~(1 << i0) & ~(1 << j)]
        pf[S] = tot
    return pf

def pf_full(M):
    N = len(M)
    if N % 2:
        return 0
    return pf_subsets(M, N)[(1 << N) - 1]

def mat_inv_frac(M):
    N = len(M)
    A = [[Fraction(M[i][j]) for j in range(N)] + [Fraction(int(i == j)) for j in range(N)] for i in range(N)]
    for c in range(N):
        piv = next(r for r in range(c, N) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(N):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[N:] for row in A]

def perm_sign(seq):
    """sign of the permutation that sorts seq (distinct entries)."""
    seq = list(seq)
    s = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s

def pair_partitions(slots):
    """yield (sign, pairs) for perfect matchings of the list slots; sign is the Pfaffian sign."""
    if not slots:
        yield 1, []
        return
    s0 = slots[0]
    for k in range(1, len(slots)):
        sign0 = -1 if (k - 1) % 2 else 1
        rest = slots[1:k] + slots[k+1:]
        for sg, pr in pair_partitions(rest):
            yield sign0 * sg, [(s0, slots[k])] + pr

# --------------------------------------------------- labeled crossing-graph counts

def edge_index(a):
    E = list(combinations(range(a), 2))
    return E, {e: i for i, e in enumerate(E)}

_spanning_cache = {}
def spanning_counts(a):
    """table[G_mask] = list c_t: number of D subset of G, |D|=t, no isolated vertex on [a]."""
    if a in _spanning_cache:
        return _spanning_cache[a]
    E, _ = edge_index(a)
    m = len(E)
    full = (1 << a) - 1
    cover = [0] * (1 << m)
    good = []
    for D in range(1 << m):
        cv = 0
        for i in range(m):
            if D >> i & 1:
                cv |= (1 << E[i][0]) | (1 << E[i][1])
        if cv == full:
            good.append(D)
    table = {}
    for G in range(1 << m):
        c = [0] * (m + 1)
        for D in good:
            if D & ~G == 0:
                c[bin(D).count('1')] += 1
        table[G] = c
    _spanning_cache[a] = table
    return table

def cross_strict(c1, c2):
    a, b = c1
    c, d = c2
    return 1 if (a < c < b < d or c < a < d < b) else 0

def cross_5term(c1, c2):
    a, b = c1
    c, d = c2
    return 1 - (b < c) - (d < a) - (a < c) * (d < b) - (c < a) * (b < d)

# ------------------------------------------------------------------ the pipeline

def numerators(B, V, N, Kmax, mode='distinct', mut=()):
    """Num[(t,a)] for 1<=t<Kmax."""
    n = N // 2
    Num = {}
    pfV = pf_subsets(V, N) if mode == 'distinct' else None
    pairs = [(l, r) for l in range(N) for r in range(l + 1, N)]
    for a in range(1, n + 1):
        E, eidx = edge_index(a)
        table = spanning_counts(a)
        # labeled sequences of a chords
        if mode == 'distinct':
            def gen(prefix, used):
                if len(prefix) == a:
                    yield list(prefix)
                    return
                for (l, r) in pairs:
                    if not (used >> l & 1) and not (used >> r & 1):
                        prefix.append((l, r))
                        yield from gen(prefix, used | (1 << l) | (1 << r))
                        prefix.pop()
            seqs = gen([], 0)
        else:
            def gen2(prefix):
                if len(prefix) == a:
                    yield list(prefix)
                    return
                for pr in pairs:
                    prefix.append(pr)
                    yield from gen2(prefix)
                    prefix.pop()
            seqs = gen2([])
        for chords in seqs:
            if 'orient' in mut:
                x = [v for (l, r) in chords for v in (r, l)]
            else:
                x = [v for (l, r) in chords for v in (l, r)]
            # crossing graph on labels
            G = 0
            for (i, j) in E:
                if mode == 'distinct':
                    cr = cross_strict(chords[i], chords[j])
                    if 'nested' in mut:
                        a1, b1 = chords[i]; c1, d1 = chords[j]
                        cr = 1 if (a1 < c1 < d1 < b1 or c1 < a1 < b1 < d1) else 0
                    if cr:
                        G |= 1 << eidx[(i, j)]
                else:
                    pass
            bprod = 1
            for (l, r) in chords:
                bprod *= B[l][r]
            if bprod == 0:
                continue
            if mode == 'distinct':
                S = 0
                for v in x:
                    S |= 1 << v
                pf = perm_sign(x) * pfV[S]
                if pf == 0:
                    continue
                cts = table[G]
                for t in range(1, min(Kmax, len(cts))):
                    if cts[t]:
                        Num[(t, a)] = Num.get((t, a), 0) + cts[t] * bprod * pf
            else:
                # full mode: pf by explicit pair partitions; crossing factor per D is the
                # product of 5-term values (may be any integer when endpoints repeat)
                pf = 0
                for sg, pr in pair_partitions(list(range(2 * a))):
                    term = sg
                    for (p, q) in pr:
                        term *= V[x[p]][x[q]]
                        if term == 0:
                            break
                    pf += term
                if pf == 0:
                    continue
                cv = [cross_5term(chords[i], chords[j]) for (i, j) in E]
                # sum over labeled D (spanning, t edges) of prod_{e in D} cv[e]
                m = len(E)
                full = (1 << a) - 1
                for D in range(1, 1 << m):
                    t = bin(D).count('1')
                    if t >= Kmax:
                        continue
                    cvr = 0; w = 1
                    for k in range(m):
                        if D >> k & 1:
                            cvr |= (1 << E[k][0]) | (1 << E[k][1])
                            w *= cv[k]
                            if w == 0:
                                break
                    if w and cvr == full:
                        Num[(t, a)] = Num.get((t, a), 0) + w * bprod * pf
    return Num

def build_B(A, z, mut=()):
    N = len(A)
    B = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            v = z * A[i][j]
            if j == i + 1 and i % 2 == 0:
                v += 1
            B[i][j] = v
            B[j][i] = -v
    return B

def haf_mod_formula(A, K, mode='distinct', mut=(), stats=None, check_samples=False):
    N = len(A)
    if N % 2:
        return 0
    if N == 0:
        return 1 % (1 << K)
    n = N // 2
    samples = []
    for z in range(0, 2 * n + 1):
        B = build_B(A, z, mut)
        P = pf_full(B)
        if P == 0:
            if stats is not None:
                stats['singular'] = stats.get('singular', 0) + 1
            continue
        Binv = mat_inv_frac(B)
        V = [[P * Binv[i][j] for j in range(N)] for i in range(N)]
        for row in V:
            for v in row:
                assert v.denominator == 1, "V not integral"
        V = [[int(v) for v in row] for row in V]
        Num = numerators(B, V, N, K, mode, mut)
        F = P
        for (t, a), num in Num.items():
            if 'Pa' in mut:
                den = factorial(a) * P ** a
            else:
                den = factorial(a) * P ** (a - 1)
            if 'nofact' in mut:
                den = P ** (a - 1)
            q, r = divmod(num, den)
            if r != 0:
                if mut:
                    q = Fraction(num, den)
                else:
                    raise AssertionError(f"inexact division t={t} a={a} num={num} den={den}")
            if stats is not None and num != 0:
                v2 = (factorial(a) & -factorial(a)).bit_length() - 1
                stats['max_v2_afact'] = max(stats.get('max_v2_afact', 0), v2)
                stats['max_a'] = max(stats.get('max_a', 0), a)
                stats['max_t'] = max(stats.get('max_t', 0), t)
                if P % 2 == 0:
                    stats['even_P_layers'] = stats.get('even_P_layers', 0) + 1
            sgn = 1 if 'nosign' in mut else (-1) ** a
            tt = t
            if 'trunc_short' in mut and t >= K - 1:
                continue
            F += (-2) ** tt * sgn * q
        if check_samples:
            # direct definition of F_K(z)
            Fd = 0
            for mu in perfect_matchings(list(range(N))):
                p = perm_sign([v for e in mu for v in e])
                for (i, j) in mu:
                    p *= B[i][j]
                c = crossing_number(mu)
                Fd += p * sum((-2) ** t * comb(c, t) for t in range(K))
            assert Fd == F, f"sample mismatch z={z}: {F} vs {Fd}"
        samples.append((z, F))
        if len(samples) == n + 1:
            break
    assert len(samples) == n + 1
    if 'early_mod' in mut:
        samples = [(z, F % (1 << K)) for z, F in samples]
    lead = Fraction(0)
    for k, (zk, Fk) in enumerate(samples):
        den = 1
        for j, (zj, _) in enumerate(samples):
            if j != k:
                den *= (zk - zj)
        lead += Fraction(Fk, den)
    if lead.denominator != 1:
        if mut:
            # a wrong variant may produce a non-integer; map to a residue anyway
            num, den = lead.numerator, lead.denominator
            if den % 2 == 0:
                return ('nonint', str(lead))
            return num * pow(den, -1, 1 << K) % (1 << K)
        raise AssertionError(f"leading coefficient not integral: {lead}")
    return int(lead) % (1 << K)

# --------------------------------------------------------------------- test inputs

def sym(N, f):
    A = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            A[i][j] = A[j][i] = f(i, j)
    return A

def test_inputs(rng, Nmax):
    cases = []
    for N in range(0, Nmax + 1):
        cases.append((f"complete{N}", sym(N, lambda i, j: 1)))
        if N >= 2:
            cases.append((f"even{N}", sym(N, lambda i, j: 2 * rng.randint(-5, 5))))
            cases.append((f"neg_big{N}", sym(N, lambda i, j: rng.randint(-10**9, 10**9))))
            cases.append((f"rand_small{N}", sym(N, lambda i, j: rng.randint(-3, 3))))
            # path: exactly one perfect matching when N even
            cases.append((f"path{N}", sym(N, lambda i, j: 1 if j == i + 1 else 0)))
            # star: zero perfect matchings for N>=4
            cases.append((f"star{N}", sym(N, lambda i, j: 1 if i == 0 else 0)))
            # isolated vertex 0, complete elsewhere
            cases.append((f"isolated{N}", sym(N, lambda i, j: 0 if i == 0 else rng.randint(1, 7))))
            # singular sample z=1: Pf(J+A^-) = 0 because the (0,1) block is 1 - z
            cases.append((f"sing1_{N}", sym(N, lambda i, j: -1 if (j == i + 1 and i % 2 == 0) else 0)))
            cases.append((f"sing1mix_{N}", sym(N, lambda i, j: -1 if (i, j) == (0, 1) else rng.randint(0, 3) * (j != i + 1 or i % 2 == 1))))
            # odd/even interleaved worst: all weights 2^K-1 like residues
            cases.append((f"resid{N}", sym(N, lambda i, j: rng.randint(0, 255))))
        if N >= 2 and N % 2 == 0:
            h = N // 2
            # bipartite between first half and second half: haf = per(biadjacency)
            Mb = [[rng.randint(-4, 4) for _ in range(h)] for _ in range(h)]
            A = sym(N, lambda i, j: Mb[i][j - h] if (i < h <= j) else 0)
            cases.append((f"bip{N}", A, Mb))
            # bipartite interleaved (odd/even vertices)
            A2 = sym(N, lambda i, j: Mb[i // 2][j // 2] if (i % 2 == 0 and j % 2 == 1) else (Mb[j // 2][i // 2] if (i % 2 == 1 and j % 2 == 0) else 0))
            cases.append((f"bipI{N}", A2, Mb))
            # all mutually crossing perfect matching only: chords (i, i+h)
            cases.append((f"allcross{N}", sym(N, lambda i, j: 3 if j == i + h else 0)))
            # all crossing + complete, odd weights
            cases.append((f"crossheavy{N}", sym(N, lambda i, j: 1 + 2 * rng.randint(0, 3) if j == i + h else rng.randint(0, 1))))
    return cases

def run_tests(Nmax=8, Ks=range(1, 9), mode='distinct', seed=1, out=None, check_samples_upto=6):
    rng = random.Random(seed)
    cases = test_inputs(rng, Nmax)
    count = 0
    fails = []
    stats = {}
    for case in cases:
        name, A = case[0], case[1]
        N = len(A)
        h = haf_brute(A)
        if len(case) == 3:
            assert h == per_brute(case[2]), name
        for K in Ks:
            want = h % (1 << K)
            got = haf_mod_formula(A, K, mode=mode, stats=stats, check_samples=(N <= check_samples_upto))
            count += 1
            if got != want:
                fails.append((name, K, got, want, A))
    return count, fails, stats

def mutation_tests(seed=2):
    rng = random.Random(seed)
    muts = ['nosign', 'orient', 'nested', 'Pa', 'nofact', 'early_mod', 'trunc_short']
    res = {}
    cases = [c for c in test_inputs(rng, 8) if len(c[1]) in (6, 8)]
    for mut in muts:
        detected = None
        for case in cases:
            name, A = case[0], case[1]
            h = haf_brute(A)
            for K in range(2, 9):
                got = haf_mod_formula(A, K, mut=(mut,))
                if got != h % (1 << K):
                    detected = (name, K, got, h % (1 << K))
                    break
            if detected:
                break
        res[mut] = detected
    return res

if __name__ == '__main__':
    import time
    what = sys.argv[1] if len(sys.argv) > 1 else 'main'
    t0 = time.time()
    if what == 'main':
        Nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 8
        Kmax = int(sys.argv[3]) if len(sys.argv) > 3 else 8
        cnt, fails, stats = run_tests(Nmax, range(1, Kmax + 1))
        print(json.dumps({'cases': cnt, 'fails': len(fails), 'stats': stats, 'sec': round(time.time() - t0, 1)}))
        for f in fails[:5]:
            print('FAIL', f)
    elif what == 'mut':
        print(json.dumps({k: (list(map(str, v)) if v else None) for k, v in mutation_tests().items()}, indent=1))
    print('time', round(time.time() - t0, 1), file=sys.stderr)

# ------------------------------------------------- one pass for all K (for N=10)

def haf_mod_formula_allK(A, Kmax, stats=None):
    """returns {K: residue} for K=1..Kmax using one numerator pass (Num for t<Kmax)."""
    N = len(A)
    if N % 2:
        return {K: 0 for K in range(1, Kmax + 1)}
    if N == 0:
        return {K: 1 for K in range(1, Kmax + 1)}
    n = N // 2
    samples = []
    for z in range(0, 2 * n + 1):
        B = build_B(A, z)
        P = pf_full(B)
        if P == 0:
            if stats is not None:
                stats['singular'] = stats.get('singular', 0) + 1
            continue
        Binv = mat_inv_frac(B)
        V = [[P * Binv[i][j] for j in range(N)] for i in range(N)]
        assert all(v.denominator == 1 for row in V for v in row)
        V = [[int(v) for v in row] for row in V]
        Num = numerators(B, V, N, Kmax, 'distinct')
        layer = {}
        for (t, a), num in Num.items():
            den = factorial(a) * P ** (a - 1)
            q, r = divmod(num, den)
            assert r == 0, ('inexact', t, a)
            layer[t] = layer.get(t, 0) + (-1) ** a * q
            if stats is not None and num != 0:
                v2 = (factorial(a) & -factorial(a)).bit_length() - 1
                stats['max_v2_afact'] = max(stats.get('max_v2_afact', 0), v2)
                stats['max_a'] = max(stats.get('max_a', 0), a)
                stats['max_t'] = max(stats.get('max_t', 0), t)
        FK = {}
        for K in range(1, Kmax + 1):
            FK[K] = P + sum((-2) ** t * s for t, s in layer.items() if t < K)
        samples.append((z, FK))
        if len(samples) == n + 1:
            break
    res = {}
    for K in range(1, Kmax + 1):
        lead = Fraction(0)
        for k, (zk, Fk) in enumerate(samples):
            den = 1
            for j, (zj, _) in enumerate(samples):
                if j != k:
                    den *= (zk - zj)
            lead += Fraction(Fk[K], den)
        assert lead.denominator == 1
        res[K] = int(lead) % (1 << K)
    return res

def run_allK(Nlist, Kmax, seed=3):
    rng = random.Random(seed)
    cases = [c for c in test_inputs(rng, max(Nlist)) if len(c[1]) in Nlist]
    count, fails, stats = 0, [], {}
    for case in cases:
        name, A = case[0], case[1]
        h = haf_brute(A)
        if len(case) == 3:
            assert h == per_brute(case[2]), name
        res = haf_mod_formula_allK(A, Kmax, stats)
        for K in range(1, Kmax + 1):
            count += 1
            if res[K] != h % (1 << K):
                fails.append((name, K, res[K], h % (1 << K)))
        print(name, 'ok' if not fails else 'FAIL', flush=True)
    return count, fails, stats
