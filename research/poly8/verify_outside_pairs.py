"""Audit the two- and three-outside exclusions for both eight-term CRT frames.

This enumerates the original ordered input factors, without search-orbit
pruning. The output quotient and small forced-factor tests are independent
of outside_pairs.py. Four-outside counts are necessary conditions only.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import subprocess

from crt_seed import jet_evaluations
from verify import coefficient_errors, read_terms
from verify_extensions import bit_vector
from verify_rank7 import require
from verify_rank7_flats import echelon


def sums(rows):
    values = [0]
    for row in rows:
        values += [x ^ row for x in values]
    return values


def outer(a, b, n):
    return sum(b << (n * i) for i in range(n) if a >> i & 1)


def dual_coordinates(orders):
    images, mods = jet_evaluations(8, orders, True)
    E = [
        [
            sum(((v >> j) & 1) << k for k, v in enumerate(row))
            for j in range(m.bit_length() - 1)
        ]
        for row, m in zip(images, mods)
    ]
    # Row-reduce the 64 equations mapping block coefficients to matrix
    # entries. Each equation retains its functional on the ambient entries.
    columns = [outer(a, b, 8) for P in E for a, b in product(P, repeat=2)]
    pivots = {}
    checks = []

    def simplify(row, tag):
        while row:
            low = row & -row
            if low not in pivots:
                break
            a, b = pivots[low]
            row ^= a
            tag ^= b
        return row, tag

    for i in range(64):
        row = sum(((v >> i) & 1) << j for j, v in enumerate(columns))
        row, tag = simplify(row, 1 << i)
        if row:
            pivots[row & -row] = row, tag
        else:
            checks.append(tag)
    require(len(pivots) == len(columns), "nonunique block coordinates")
    recover = []
    for j in range(len(columns)):
        remaining, tag = simplify(1 << j, 0)
        require(not remaining, "missing local coordinate")
        recover.append(tag)
    dual = recover + checks

    def encode(p):
        return sum(((p & f).bit_count() % 2) << j for j, f in enumerate(dual))

    require(
        all(encode(c) == 1 << j for j, c in enumerate(columns))
        and len(echelon(dual)) == 64,
        "invalid inverse or quotient syndrome",
    )
    return mods, len(columns), encode


@cache
def slices(m):
    d = m.bit_length() - 1
    # Compute t^(i+j) by repeated shifts and modular reduction.
    powers = [1]
    for _ in range(2 * d - 2):
        v = powers[-1] << 1
        powers.append(v ^ m if (v >> d) else v)
    return tuple(
        sum(
            ((powers[i + j] >> k) & 1) << (d * i + j)
            for i, j in product(range(d), repeat=2)
        )
        for k in range(d)
    )


def atoms(d):
    return [outer(a, b, d) for a, b in product(range(1, 1 << d), repeat=2)]


def solve(binary, jobs):
    lines = [
        " ".join(map(str, (i, len(H), len(P), r, 0, *H, *P)))
        for i, (H, P, r) in enumerate(jobs)
    ]
    answers = subprocess.check_output(
        [binary], input="\n".join(lines) + "\n", text=True
    ).splitlines()
    require(len(answers) == len(lines), "missing raw-span result")
    results = []
    for j, line in enumerate(answers):
        i, status, *_ = line.split()
        require(
            int(i) == j and status in ("EXCLUDED", "FOUND"),
            "nonexhaustive local verdict",
        )
        results.append(status == "FOUND")
    return results


def output_quotients(binary, m):
    d = m.bit_length() - 1
    spaces = {
        tuple(sorted(sums(rows)))
        for k in range(d + 1)
        for rows in combinations(range(1, 1 << d), k)
        if len(set(sums(rows))) == 1 << k
    }
    H = sums(slices(m))
    ranks = {}
    pending = []
    keys = []
    for K in sorted(spaces):
        remaining = [
            H[z]
            for z in range(1, 1 << d)
            if all(not ((z & u).bit_count() % 2) for u in K)
        ]
        r0 = len(echelon(remaining))
        if not remaining:
            ranks[K] = 0
            continue
        for r in range(r0, 7):
            keys.append((K, r))
            pending.append((remaining, atoms(d), r))
    for (K, r), ok in zip(keys, solve(binary, pending)):
        if ok:
            ranks.setdefault(K, r)
    full = ranks[0,]
    require(
        len(ranks) == len(spaces)
        and all(full - r <= 2 * (len(K).bit_length() - 1) for K, r in ranks.items()),
        "projected-rank loss bound failed",
    )

    # An optimal realization at full two-per-output saving must live in
    # the retained low-order square. Try forcing every offending product.
    forced = []
    for K, r in ranks.items():
        h = len(K).bit_length() - 1
        if not h or full - r != 2 * h or h > 2:
            continue
        require(
            m in (4, 8) and K == tuple(j << (d - h) for j in range(1 << h)),
            "unexpected equality case",
        )
        goal = [H[1 << j] for j in range(d - h)]
        for a, b in product(range(1, 1 << d), repeat=2):
            if a < 1 << (d - h) and b < 1 << (d - h):
                continue
            fixed = outer(a, b, d)

            def quotient(p):
                return min(p, p ^ fixed)

            forced.append(
                (
                    [quotient(v) for v in goal],
                    sorted({quotient(v) for v in atoms(d)} - {0}),
                    r - 1,
                )
            )
    require(
        not any(solve(binary, forced)), "a forced factor escaped the retained square"
    )
    return ranks


def eligible_kernels(mods, ranks, dim, required):
    # Only local intersections matter. In the cases used below their
    # dimensions must already sum to the entire allowed output dimension.
    def visit(i, left, saved, Ks):
        if i == len(mods):
            if left == 0 and saved >= required:
                yield tuple(Ks)
            return
        table = ranks[mods[i]]
        for K, r in table.items():
            h = len(K).bit_length() - 1
            if h <= left:
                yield from visit(i + 1, left - h, saved + table[0,] - r, Ks + [K])

    return list(visit(0, dim, 0, []))


def triple_masks(mods, kernels):
    offset = 0
    mask = 0
    directions = []
    for m, K in zip(mods, kernels):
        d = m.bit_length() - 1
        h = len(K).bit_length() - 1
        if h:
            require(
                m in (4, 8) and K == tuple(j << (d - h) for j in range(1 << h)),
                "bad tight jet",
            )
            cells = sum(
                1 << (a * d + b)
                for a, b in product(range(d), repeat=2)
                if max(a, b) >= d - h
            )
            mask |= cells << offset
            directions.extend((slices(m)[j] & cells) << offset for j in range(d - h, d))
        offset += d * d
    x, y = directions
    require(x and y and x != y, "lost outputs are not independent")
    return mask, {x, y, x ^ y}


def residual_histogram(binary, moduli, groups):
    # Keep each original unordered pair, even when a symmetry maps it to
    # another pair. Equal differences have identical residual tensors.
    deltas = Counter(
        a ^ b for group in groups.values() for (_, a), (_, b) in combinations(group, 2)
    )
    pieces = {}
    spaces = {}
    for delta in deltas:
        value = delta
        blocks = []
        for m in moduli:
            d = m.bit_length() - 1
            D = value % (1 << (d * d))
            value >>= d * d
            blocks.append((m, D))
            if (m, D) in spaces:
                continue
            H = slices(m)
            targets = [(*H, D)]
            targets.extend(
                tuple(z ^ (D if w >> j & 1 else 0) for j, z in enumerate(H))
                for w in range(1, 1 << d)
            )
            spaces[m, D] = [
                (d, tuple(v for _, v in echelon(target))) for target in targets
            ]
        pieces[delta] = blocks
    all_spaces = set().union(*map(set, spaces.values()))
    minimum = {key: 0 for key in all_spaces if not key[1]}
    for budget in range(1, 10):
        batch = sorted(
            (d, H) for d, H in all_spaces - minimum.keys() if len(H) <= budget
        )
        for key, ok in zip(
            batch, solve(binary, [(H, atoms(d), budget) for d, H in batch])
        ):
            if ok:
                minimum[key] = budget
    require(len(minimum) == len(all_spaces), "missing local completion rank")
    best = Counter()
    for delta, blocks in pieces.items():
        costs = [[minimum[s] for s in spaces[key]] for key in blocks]
        # A mixed common weight requires the full list of local slices and D.
        # A pure weight can change the cost in a single block.
        generic = sum(row[0] for row in costs)
        saved = max(max(0, row[0] - min(row[1:])) for row in costs)
        best[generic - saved] += deltas[delta]
    return best


def transport_frames(orders):
    # Each rational-order permutation gives a native rank-one set. Check
    # both input basis changes on those sets and on all monomial products.
    frames = {}
    for layout in set(permutations(orders)):
        images, mods = jet_evaluations(8, layout, True)
        native = set()
        for row, m in zip(images, mods):
            E = [
                sum(((v >> j) & 1) << k for k, v in enumerate(row))
                for j in range(m.bit_length() - 1)
            ]
            values = sums(E)[1:]
            native.update(product(values, repeat=2))
        frames[layout] = native

    def translate_poly(w, n):
        return sum(
            (sum((w >> j & 1) * comb(j, i) for j in range(i, n)) % 2) << i
            for i in range(n)
        )

    def reverse(w, n):
        return int(format(w, f"0{n}b")[::-1], 2)

    for change in (translate_poly, reverse):
        for i, j in product(range(8), repeat=2):
            a, b = change(1 << i, 8), change(1 << j, 8)
            value = 0
            for k in range(8):
                if a >> k & 1:
                    value ^= b << k
            require(
                value == change(1 << (i + j), 15),
                "coordinate change fails on a basis pair",
            )
        action = [
            sum(((w & change(1 << j, 8)).bit_count() % 2) << j for j in range(8))
            for w in range(256)
        ]
        for (a, b, c), native in frames.items():
            target = (b, a, c) if change == translate_poly else (c, b, a)
            require(
                {(action[u], action[v]) for u, v in native} == frames[target],
                "wrong frame image",
            )
    require(
        len(frames) == 3 and len(set(map(frozenset, frames.values()))) == 3,
        "wrong frame orbit",
    )


def counts(binary, orders, ranks):
    mods, width, encode = dual_coordinates(orders)
    local = (1 << width) - 1
    groups = defaultdict(list)
    # Byte lookups evaluate all 64 dual functionals by linearity.
    lookup = [[encode(b << (8 * j)) for b in range(256)] for j in range(8)]

    def address(a, b):
        v = 0
        for j in range(8):
            if a >> j & 1:
                v ^= lookup[j][b]
        return v

    mapped = {}
    for a, b in product(range(1, 256), repeat=2):
        v = address(a, b)
        mapped[a, b] = v
        if v >> width:
            groups[v >> width].append(((a, b), v & local))

    # Independent orbit count by Burnside, without canonicalizing a pair.
    shift = [
        sum(
            ((a & sum(1 << j for j in range(i + 1) if comb(i, j) % 2)).bit_count() % 2)
            << i
            for i in range(8)
        )
        for a in range(256)
    ]
    actions = (
        lambda u, v: (u, v),
        lambda u, v: (v, u),
        lambda u, v: (shift[u], shift[v]),
        lambda u, v: (shift[v], shift[u]),
    )
    fixed = [0] * 4
    for g in groups.values():
        if len(g) < 2:
            continue
        for (p, _), (q, _) in combinations(g, 2):
            for i, f in enumerate(actions):
                a, b = f(*p), f(*q)
                fixed[i] += (a == p and b == q) or (a == q and b == p)
    require(sum(fixed) % 4 == 0, "Burnside count not integral")

    hist = residual_histogram(binary, mods, groups)
    expected_hist = {
        (2, 2, 3): {24: 69, 25: 58353, 26: 10800},
        (3, 3, 1): {24: 24, 25: 69778, 26: 24738, 27: 1310},
    }
    require(hist == expected_hist[orders], "pair completion ranks differ")
    # Independent pair-exclusion proof: projecting off the common output
    # leaves at least 24 local products for all nonzero 15-bit weights.
    blocks = [len(slices(m)) for m in mods]
    costs = Counter()
    for w in range(1, 1 << sum(blocks)):
        value = w
        needed = 0
        for m, d in zip(mods, blocks):
            k = value % (1 << d)
            pure = k != 0 and w.bit_count() == k.bit_count()
            needed += ranks[m][(0, k) if pure else (0,)]
            value >>= d
        costs[needed] += 1
    require(min(costs) == 24 and sum(costs.values()) == 32767, "bad two-slot bound")
    kernels = eligible_kernels(mods, ranks, 2, 4)
    constraints = [triple_masks(mods, K) for K in kernels]
    triples = passed = 0
    for group in groups.values():
        if len(group) < 3:
            continue
        vals = [v for _, v in group]
        for a, b, c in combinations(vals, 3):
            triples += 1
            x, y = a ^ c, b ^ c
            for mask, axes in constraints:
                u, v = x & mask, y & mask
                if u != v and u in axes and v in axes:
                    passed += 1
    four = sum(comb(len(g), 4) for g in groups.values())
    four_spaces = len(eligible_kernels(mods, ranks, 3, 5))
    expected_four = {(2, 2, 3): (825664, 141), (3, 3, 1): (2230855, 106)}
    require(
        (four, four_spaces) == expected_four[orders],
        "four-slot prefilter counts differ",
    )
    out = sum(map(len, groups.values()))
    expected = {
        (2, 2, 3): (64851, 51462, 69222, 17495, 4, 253766),
        (3, 3, 1): (64819, 49336, 95850, 24175, 3, 480446),
    }[orders]
    require(
        (out, len(groups), fixed[0], sum(fixed) // 4, len(kernels), triples) == expected
        and passed == 0,
        "independent coverage mismatch",
    )
    path = Path("fixtures") / f"p8-two-outside-{''.join(map(str,orders))}.txt"
    n, terms = read_terms(path)
    outside = []
    for u, v, w in terms:
        if mapped[bit_vector(u), bit_vector(v)] >> width:
            outside.append(bit_vector(w))
    require(
        n == 8
        and len(terms) == 26
        and not coefficient_errors(n, terms)
        and len(outside) == 2
        and outside[0] == outside[1] != 0,
        "invalid sharpness witness",
    )
    print(f"{orders}: independently refitted pair costs {dict(sorted(hist.items()))}")
    print(
        f"{orders}: Burnside fixed {fixed}; 32767 output weights: {dict(sorted(costs.items()))}"
    )
    print(
        f"{triples} triples, {len(kernels)} tight output planes, {passed} pass; "
        f"four-slot prefilters: {four} same-residue subsets and {four_spaces} output three-spaces"
    )


def small_control():
    # W consists of the two diagonal entries of a 2-by-2 matrix.
    # Allow at most one diagonal product. Membership in its span checks
    # whether its two output bits can independently supply both slices.
    P = atoms(2)
    outer_points = [p for p in P if p & 6]
    yes = no = 0
    for a, b in combinations(outer_points, 2):
        for w in (1, 2, 3):
            direct = any(
                all(
                    h in sums([v for v, on in zip((1, 8), keep) if on])
                    for h in [1 ^ (a ^ b if w & 1 else 0), 8 ^ (a ^ b if w & 2 else 0)]
                )
                for keep in ((1, 0), (0, 1))
            )
            delta = a ^ b
            pure = (delta & 6) == 0
            residual = [1 ^ (delta if w & 1 else 0), 8 ^ (delta if w & 2 else 0)]
            cost = sum(any(z & bit for z in residual) for bit in (1, 8))
            require(direct == (pure and cost <= 1), "two-bit residual control failed")
            yes += direct
            no += not direct
    require(yes > 0 and no > 0, "missing positive or negative control")
    print(f"two-bit direct control: {yes} completions, {no} exclusions")

    # Two diagonal target slices, no remaining paid local factors. Test
    # all output assignments directly, then test just the input differences.
    successes = 0
    for a, b, c in combinations(outer_points, 3):
        direct = False
        for weights in product((1, 2, 3), repeat=3):
            result = [0, 0]
            for point, w in zip((a, b, c), weights):
                for j in range(2):
                    if w >> j & 1:
                        result[j] ^= point
            direct |= result == [1, 8]
        x, y = a ^ c, b ^ c
        expected = x != y and x in (1, 8, 9) and y in (1, 8, 9)
        require(
            direct == expected,
            "three-outside basis test disagrees with direct evaluation",
        )
        successes += direct
    require(successes == 2, "two-bit triple control counts differ")
    print(
        f"two-bit triple control: {successes} completions among {comb(len(outer_points),3)}"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("raw_span_binary")
    args = p.parse_args()
    small_control()
    local = {m: output_quotients(args.raw_span_binary, m) for m in (2, 4, 7, 8, 11, 13)}
    for layout in ((2, 2, 3), (3, 3, 1)):
        transport_frames(layout)
        counts(args.raw_span_binary, layout, local)
