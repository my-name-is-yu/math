"""End-to-end reference: the truncated formula of break-K2.md section 1, evaluated literally.

    per(A) mod 2^K  =  sum over repair branches (sign, B) of  V(B),
    V(B) = sum_{t<K}  norm_t( Num_t ),
    Num_t = sum_{H labeled graph on [t], s=|H| < K-t}  (-2)^(t+s)
            sum_{x = ((x0<x1),(x2<x3),...)}  prod_k (-1)^(x_{2k+1}-x_{2k}-1)  prod_{kl in H} chi(x-pair k, x-pair l)
            sum_{y = ((y0>y1),(y2>y3),...)}  det B * prod_j B[x_j,y_j] * det(U[y_i,x_j])_{i,j<2t}
    computed modulo 2^(K+v), v=v2(t!), with U = B^{-1} mod 2^(K+v);
    norm_t: take the representative r in [0,2^(K+v)), check 2^v | r, return (r/2^v)*odd(t!)^{-1} mod 2^K.

x and y run over ALL tuples (rows/columns may repeat); chi is the claimed polynomial used
uniformly (also on repeated endpoints). The y-sum uses the determinant of U[y,x] directly
(no expansion into permutations, no pinning, no grouping).

When the literal (x,y) double loop is too large, the repeated-row x tuples are still
sampled and computed literally (their value must be exactly 0); the rest of them are
skipped *only* on the ground that det(U[y,x]) has two equal columns.  This is reported.
"""
import random
import sys
from itertools import product, permutations
from math import factorial
from common import (chi_poly, rank_f2, inverse_mod_2pow, repair_branches, labeled_graphs,
                    det_bareiss, v2)

LITERAL_LIMIT = 60000      # max (#x * #y) for a full literal double loop
SAMPLE_REPEATED = 12       # sampled repeated-row x tuples when not fully literal


class Stats:
    def __init__(self):
        self.skipped_repeated_x = 0
        self.sampled_repeated_x = 0
        self.sampled_nonzero = 0
        self.literal_repeated_x = 0
        self.literal_repeated_nonzero = 0
        self.div_fail = 0


def det_mod(M, P):
    return det_bareiss(M) % P


def Y_of_x(B, U, dB, x, ypairs, P):
    m = len(x)
    tot = 0
    for ys in product(ypairs, repeat=m // 2):
        y = [c for pr in ys for c in pr]
        pb = 1
        for j in range(m):
            pb = pb * B[x[j]][y[j]] % P
            if pb == 0:
                break
        if pb == 0:
            continue
        dm = det_mod([[U[y[i]][x[j]] for j in range(m)] for i in range(m)], P)
        tot = (tot + pb * dm) % P
    return dB * tot % P


def branch_value(B, K, chi=chi_poly, stats=None, rng=None, mode="claim"):
    """mode: 'claim' = as written; 'mod2K' = numerators only mod 2^K (wrong precision);
             'perH' = divide each labeled graph's sum by t! separately;
             'perX' = divide each x-tuple's contribution by t! separately."""
    N = len(B)
    res = 0
    pairs = [(a, b) for a in range(N) for b in range(a + 1, N)]
    ypairs = [(c, d) for c in range(N) for d in range(N) if c > d]
    for t in range(K):
        v = v2(factorial(t))
        odd = factorial(t) >> v
        P = 1 << (K + v) if mode != "mod2K" else 1 << K
        U, dB = inverse_mod_2pow(B, P)
        graphs = labeled_graphs(t, K - 1 - t)
        nx = len(pairs) ** t
        ny = len(ypairs) ** t
        full = nx * ny <= LITERAL_LIMIT
        num = 0
        perH = [0] * len(graphs)
        perX_vals = []
        if full:
            xiter = product(pairs, repeat=t)
            nskip = 0
        else:
            # distinct-row tuples only; repeated-row tuples are sampled below
            xiter = (tuple((p[2 * k], p[2 * k + 1]) for k in range(t))
                     for p in permutations(range(N), 2 * t)
                     if all(p[2 * k] < p[2 * k + 1] for k in range(t))) if 2 * t <= N else iter(())
            ndist = 0
            if 2 * t <= N:
                ndist = factorial(N) // factorial(N - 2 * t) // (2 ** t)
            nskip = nx - ndist
            if stats:
                stats.skipped_repeated_x += nskip
        for xs in xiter:
            x = [r for pr in xs for r in pr]
            repeated = len(set(x)) < 2 * t
            Yx = Y_of_x(B, U, dB, x, ypairs, P)
            if repeated and stats:
                stats.literal_repeated_x += 1
                if Yx != 0:
                    stats.literal_repeated_nonzero += 1
            if Yx == 0:
                continue
            dist = 1
            for a, b in xs:
                if (b - a - 1) & 1:
                    dist = -dist
            contribX = 0
            for gi, H in enumerate(graphs):
                s = len(H)
                w = 1
                for k, l in H:
                    w *= chi(xs[k], xs[l])
                    if w == 0:
                        break
                if w == 0:
                    continue
                term = (-2) ** (t + s) * dist * w * Yx
                num += term
                perH[gi] += term
                contribX += term
            perX_vals.append(contribX % P)
        # sampled literal check of the skipped repeated-row tuples (each must give exactly 0)
        if nskip and stats is not None:
            rr = rng or random.Random(1)
            got = 0
            while got < SAMPLE_REPEATED:
                xs = [rr.choice(pairs) for _ in range(t)]
                x = [r for pr in xs for r in pr]
                if len(set(x)) == 2 * t:
                    continue
                got += 1
                stats.sampled_repeated_x += 1
                if 2 * t <= 6 and Y_of_x(B, U, dB, x, ypairs, P) != 0:
                    stats.sampled_nonzero += 1
                elif 2 * t > 6:
                    # y-loop too long: evaluate the determinant factor for random y only
                    y = [rr.randrange(N) for _ in range(2 * t)]
                    if det_mod([[U[y[i]][x[j]] for j in range(2 * t)] for i in range(2 * t)], P) != 0:
                        stats.sampled_nonzero += 1
        Mk = 1 << K
        inv_odd = pow(odd, -1, Mk)
        if mode in ("claim", "mod2K"):
            r = num % P
            if r % (1 << v) != 0:
                if stats:
                    stats.div_fail += 1
            res += (r >> v) * inv_odd
        elif mode == "perH":
            for val in perH:
                r = val % P
                if r % (1 << v) != 0 and stats:
                    stats.div_fail += 1
                res += (r >> v) * inv_odd
        elif mode == "perX":
            for r in perX_vals:
                if r % (1 << v) != 0 and stats:
                    stats.div_fail += 1
                res += (r >> v) * inv_odd
    return res % (1 << K)


def claim_per_mod(A, K, chi=chi_poly, stats=None, rng=None, mode="claim", shortcut=True):
    N = len(A)
    Mk = 1 << K
    Ares = [[a % Mk for a in row] for row in A]          # standard residues, lifted
    if N == 0:
        return 1 % Mk
    d = N - rank_f2(Ares)
    if shortcut and d >= 2 * K - 1:
        return 0
    tot = 0
    for sg, B in repair_branches(Ares):
        tot += sg * branch_value(B, K, chi=chi, stats=stats, rng=rng, mode=mode)
    return tot % Mk
