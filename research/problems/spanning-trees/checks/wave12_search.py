"""Search complementary nonzero principal-minor pairs under local GL(2)."""

import argparse
import csv
from functools import lru_cache
from itertools import permutations
from random import Random
from sys import stdout

from wave11_eval import mul as multiply_256
from wave11_pivot import multiply as multiply_16


@lru_cache(None)
def arithmetic(q):
    multiply = multiply_256 if q == 256 else lambda a, b: multiply_16(a, b, q)
    times = tuple(tuple(multiply(a, b) for b in range(q)) for a in range(q))
    inverse = (0,) + tuple(row.index(1) for row in times[1:])
    return times, inverse


def sample(n, q, family, rng):
    weights = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j or (family == "symmetric" and j < i):
                continue
            weight = 0 if family == "digraph" and rng.randrange(2) else rng.randrange(1, q)
            weights[i][j] = weight
            if family == "symmetric":
                weights[j][i] = weight
    return weights


def principal_minors(weights, times, inverse):
    n = len(weights)
    minors = [1]
    for mask in range(1, 1 << n):
        indices = [i for i in range(n) if mask >> i & 1]
        rows = [[weights[i][j] for j in indices] for i in indices]
        determinant = 1
        for k in range(len(rows)):
            pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
            if pivot is None:
                determinant = 0
                break
            rows[k], rows[pivot] = rows[pivot], rows[k]
            scale = rows[k][k]
            determinant = times[determinant][scale]
            for i in range(k + 1, len(rows)):
                factor = times[rows[i][k]][inverse[scale]]
                for j in range(k + 1, len(rows)):
                    rows[i][j] ^= times[factor][rows[k][j]]
        minors.append(determinant)
    return minors


def pair_stats(tensor, times):
    count, value = 0, 0
    for i in range(len(tensor) // 2):
        partner = len(tensor) - 1 - i
        count += bool(tensor[i] and tensor[partner])
        value ^= times[tensor[i]][tensor[partner]]
    return count, value


def directed_cycle_sum(weights, times):
    value = 0
    for others in permutations(range(1, len(weights))):
        route = (0,) + others + (0,)
        product = 1
        for i, j in zip(route, route[1:]):
            product = times[product][weights[i][j]]
        value ^= product
    return value


@lru_cache(None)
def fiber_indices(size, axis):
    step = 1 << axis
    return [(i, i | step) for i in range(size) if not i & step]


def transform(tensor, axis, first, second, times):
    """Rows are (1,s) for finite s and (0,1) for infinity."""
    q = len(times)
    result = tensor[:]
    for i, j in fiber_indices(len(tensor), axis):
        a, b = tensor[i], tensor[j]
        result[i] = b if first == q else a ^ times[first][b]
        result[j] = b if second == q else a ^ times[second][b]
    determinant = 1 if q in (first, second) else first ^ second
    return result, determinant


def best_rows(tensor, axis, q, times, inverse, shift_only):
    """Score all admissible row pairs, collapsing identical support masks."""
    indices = fiber_indices(len(tensor), axis)
    width = len(indices)
    alive = [0] * (q + 1)
    reversed_alive = [0] * (q + 1)
    all_fibers = reversed_all = 0
    for k, (i, j) in enumerate(indices):
        a, b = tensor[i], tensor[j]
        if not (a or b):
            continue
        bit = 1 << k
        reverse_bit = 1 << (width - k - 1)
        all_fibers |= bit
        reversed_all |= reverse_bit
        forbidden = times[a][inverse[b]] if b else q
        alive[forbidden] |= bit
        reversed_alive[forbidden] |= reverse_bit
    alive = [all_fibers ^ mask for mask in alive]
    reversed_alive = [reversed_all ^ mask for mask in reversed_alive]

    first, second = 0, q
    best = (alive[first] & reversed_alive[second]).bit_count()
    scores = 1
    if shift_only:
        candidates = ((0, t) for t in range(1, q))
    else:
        classes = {}
        for s, mask in enumerate(alive):
            group = classes.setdefault(mask, [])
            if len(group) < 2:
                group.append(s)
        groups = list(classes.values())
        candidates = (
            (group[0], other[0]) if j != i else tuple(group)
            for i, group in enumerate(groups)
            for j, other in enumerate(groups[i:], i)
            if i != j or len(group) == 2
        )
    for s, t in candidates:
        count = (alive[s] & reversed_alive[t]).bit_count()
        scores += 1
        if count < best:
            best, first, second = count, s, t
    return best, first, second, scores


def sweep_search(tensor, n, times, inverse, value, max_sweeps, shift_only=False):
    count, original_value = pair_stats(tensor, times)
    assert original_value == value
    scans, scores, moves = 0, 0, 0
    for _ in range(max_sweeps):
        moved = False
        for axis in range(n):
            best, first, second, evaluated = best_rows(
                tensor, axis, len(times), times, inverse, shift_only
            )
            scans += 1
            scores += evaluated
            if best < count:
                tensor, determinant = transform(tensor, axis, first, second, times)
                count = best
                value = times[value][determinant]
                moves += 1
                moved = True
        if not moved:
            break
    assert pair_stats(tensor, times) == (count, value)
    return count, scans, scores, moves, moved


def verify_axis_search():
    rng = Random(120001)
    for q in (16, 256):
        times, inverse = arithmetic(q)
        for axis in range(3):
            tensor = [rng.randrange(0, q) for _ in range(8)]
            tensor[0] = tensor[1] = 0
            count, _, _, _ = best_rows(tensor, axis, q, times, inverse, False)
            brute = min(
                pair_stats(transform(tensor, axis, s, t, times)[0], times)[0]
                for s in range(q + 1)
                for t in range(s + 1, q + 1)
            )
            assert count == brute


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=12)
    parser.add_argument("--starts", type=int, default=8, help="includes the original tensor")
    parser.add_argument("--sweeps", type=int, default=8)
    args = parser.parse_args()
    if min(args.samples, args.starts, args.sweeps) < 1:
        parser.error("samples, starts and sweeps must be positive")
    verify_axis_search()

    writer = csv.writer(stdout, lineterminator="\n")
    writer.writerow([
        "q", "n", "family", "sample", "Q", "identity",
        "diag_pivot", "diag_scans", "diag_scores", "diag_moves",
        "one_start", "multistart", "random_start_transforms",
        "gl2_scans", "gl2_scores", "gl2_moves", "gl2_capped",
    ])
    for q in (16, 256):
        times, inverse = arithmetic(q)
        for n in range(4, 9):
            for family_id, family in enumerate(("dense", "digraph", "symmetric")):
                for trial in range(args.samples):
                    seed = ((q * 10 + n) * 10 + family_id) * 10000 + trial
                    weights = sample(n, q, family, Random(seed))
                    tensor = principal_minors(weights, times, inverse)
                    identity, value = pair_stats(tensor, times)
                    assert value == directed_cycle_sum(weights, times)
                    assert family != "symmetric" or value == 0
                    diagonal = sweep_search(tensor, n, times, inverse, value, 1, True)
                    restarts = Random(seed + 120000000)
                    starts = [sweep_search(tensor, n, times, inverse, value, args.sweeps)]
                    for _ in range(1, args.starts):
                        initial, scaled = tensor, value
                        for axis in range(n):
                            s, t = restarts.sample(range(q + 1), 2)
                            initial, determinant = transform(initial, axis, s, t, times)
                            scaled = times[scaled][determinant]
                        starts.append(sweep_search(initial, n, times, inverse, scaled, args.sweeps))
                    best = min(item[0] for item in starts)
                    assert best >= bool(value)
                    writer.writerow([
                        q, n, family, trial, value, identity, *diagonal[:4], starts[0][0],
                        best, n * (args.starts - 1),
                        *(sum(item[i] for item in starts) for i in range(1, 5)),
                    ])


if __name__ == "__main__":
    main()
