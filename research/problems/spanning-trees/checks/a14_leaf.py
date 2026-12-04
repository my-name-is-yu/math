"""Cross-check fixed-weight leaf sets and small-leaf degree profiles in GF(2^k)."""

from collections import Counter
from functools import reduce
from heapq import heapify, heappop, heappush
from itertools import combinations, permutations, product
from operator import xor
from random import Random

from wave12_search import arithmetic


def subsets(items):
    items = tuple(sorted(items))
    for count in range(len(items) + 1):
        yield from map(frozenset, combinations(items, count))


def determinant(rows, times, inverse):
    value = 1
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        if pivot is None:
            return 0
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        value = times[value][scale]
        for i in range(col + 1, len(rows)):
            if rows[i][col]:
                factor = times[rows[i][col]][inverse[scale]]
                for j in range(col + 1, len(rows)):
                    rows[i][j] ^= times[factor][rows[col][j]]
    return value


def out_tree_polynomial(weights, core, root, labels, times, inverse):
    """Incoming row Laplacian with parent variable labels[parent]."""
    keep = sorted(core - {root})
    rows = []
    for child in keep:
        row = [times[weights[parent][child]][labels[parent]] for parent in keep]
        row[keep.index(child)] = reduce(
            xor,
            (times[weights[parent][child]][labels[parent]]
             for parent in core if parent != child),
            0,
        )
        rows.append(row)
    return determinant(rows, times, inverse)


def force_leaves(weights, leaves, root, directed, times, inverse):
    """Sum weights of trees whose leaf set contains leaves."""
    n = len(weights)
    if n == 1:
        actual = {0} if directed else set()
        return int(leaves <= actual)
    if not directed and n == 2:
        return weights[0][1]
    if directed and root in leaves:
        return 0
    core = frozenset(range(n)) - leaves
    if not core:
        return 0
    core_root = root if directed else min(core)
    value = out_tree_polynomial(weights, core, core_root, [1] * n, times, inverse)
    for child in leaves:
        attachment = reduce(xor, (weights[parent][child] for parent in core), 0)
        value = times[value][attachment]
    return value


def exact_leaves(weights, leaves, root, directed, times, inverse):
    """Evaluate an individual specified exact leaf set in O*(2^(n-|leaves|))."""
    free = frozenset(range(len(weights))) - leaves
    return reduce(xor, (
        force_leaves(weights, leaves | extra, root, directed, times, inverse)
        for extra in subsets(free)
    ), 0)


def prufer_tree(word, n):
    counts = Counter(word)
    free = [v for v in range(n) if not counts[v]]
    heapify(free)
    adjacency = [[] for _ in range(n)]
    for v in word:
        leaf = heappop(free)
        adjacency[leaf].append(v)
        adjacency[v].append(leaf)
        counts[v] -= 1
        if not counts[v]:
            heappush(free, v)
    if n >= 2:
        a, b = free
        adjacency[a].append(b)
        adjacency[b].append(a)
    return adjacency


def brute(weights, root, directed, times):
    n = len(weights)
    by_leaves, by_degree = {}, {}
    for word in product(range(n), repeat=max(0, n - 2)):
        tree = prufer_tree(word, n)
        stack = [(root, -1)]
        value = 1
        while stack:
            parent, previous = stack.pop()
            for child in tree[parent]:
                if child != previous:
                    value = times[value][weights[parent][child]]
                    stack.append((child, parent))
        profile = tuple(
            len(neighbors) - int(directed and v != root)
            for v, neighbors in enumerate(tree)
        )
        leaves = frozenset(v for v, d in enumerate(profile) if d == int(not directed))
        by_leaves[leaves] = by_leaves.get(leaves, 0) ^ value
        by_degree[profile] = by_degree.get(profile, 0) ^ value
    return by_leaves, by_degree


def compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first, *rest)


def small_leaf_profiles(n, root, directed, limit):
    if n == 1:
        if limit >= int(directed):
            yield (0,)
        return
    vertices = set(range(n))
    eligible = sorted(vertices - {root} if directed else vertices)
    leaf_degree = int(not directed)
    for count in range(1 if directed else 2, min(limit, len(eligible)) + 1):
        for leaves in combinations(eligible, count):
            internal = sorted(vertices - set(leaves))
            excess = count - (1 if directed else 2)
            for degrees in compositions(excess, len(internal)):
                profile = [leaf_degree] * n
                for vertex, degree in zip(internal, degrees):
                    profile[vertex] = leaf_degree + 1 + degree
                yield tuple(profile)


def degree_sum(weights, root, directed, profile, times, inverse):
    """Tensor product of leading-coefficient functionals on short grids."""
    n = len(weights)
    target = profile if directed or n == 1 else tuple(
        d - int(v != root) for v, d in enumerate(profile)
    )
    grids = []
    for exponent in target:
        if exponent >= len(times):
            raise ValueError("field must have more elements than every target exponent")
        nodes = range(exponent + 1)
        grid = []
        for a in nodes:
            denominator = 1
            for b in nodes:
                if a != b:
                    denominator = times[denominator][a ^ b]
            grid.append((a, inverse[denominator]))
        grids.append(grid)

    result = 0
    core = frozenset(range(n))
    for point in product(*grids):
        labels, factors = zip(*point)
        coefficient = reduce(lambda a, b: times[a][b], factors, 1)
        value = out_tree_polynomial(weights, core, root, labels, times, inverse)
        result ^= times[coefficient][value]
    return result


def slot_det(coefficients, parents, root, labels, times, inverse):
    keep = [v for v in range(len(coefficients)) if v != root]
    rows = []
    for child in keep:
        weights = [0] * len(coefficients)
        for slot, parent in enumerate(parents):
            if parent != child:
                weights[parent] ^= times[coefficients[child][slot]][labels[slot]]
        rows.append([
            reduce(xor, weights, 0) if parent == child else weights[parent]
            for parent in keep
        ])
    return determinant(rows, times, inverse)


def slot_brute(coefficients, parents, root, times):
    n = len(coefficients)
    slots = [[slot for slot, parent in enumerate(parents) if parent == v] for v in range(n)]
    result = 0
    for word in product(range(n), repeat=n - 2):
        tree = prufer_tree(word, n)
        stack = [(root, -1)]
        children = [[] for _ in range(n)]
        while stack:
            parent, previous = stack.pop()
            children[parent] = [child for child in tree[parent] if child != previous]
            stack.extend((child, parent) for child in children[parent])
        if any(len(slots[v]) != len(children[v]) for v in range(n)):
            continue
        for assignment in product(*(permutations(group) for group in slots)):
            weight = 1
            for v, order in enumerate(assignment):
                for child, slot in zip(children[v], order):
                    weight = times[weight][coefficients[child][slot]]
            result ^= weight
    return result


def inverse_basis(forms, dimension, times, inverse):
    """Extend independent rows with coordinate rows and reduce the basis."""
    order = [*forms, *(
        [int(i == j) for j in range(dimension)] for i in range(dimension)
    )]
    basis = []
    pivots = {}
    for form in order:
        row = form[:]
        for col, pivot in pivots.items():
            if row[col]:
                factor = row[col]
                row = [a ^ times[factor][b] for a, b in zip(row, pivot)]
        col = next((j for j, value in enumerate(row) if value), None)
        if col is None:
            if len(basis) < len(forms):
                return None
            continue
        pivots[col] = [times[value][inverse[row[col]]] for value in row]
        basis.append(form)
        if len(basis) == dimension:
            break

    det = 1
    rows = [row + [int(i == j) for j in range(dimension)] for i, row in enumerate(basis)]
    for col in range(dimension):
        pivot = next(i for i in range(col, dimension) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        det = times[det][scale]
        rows[col] = [times[value][inverse[scale]] for value in rows[col]]
        for i, row in enumerate(rows):
            if i != col and row[col]:
                factor = row[col]
                rows[i] = [a ^ times[factor][b] for a, b in zip(row, rows[col])]
    return det, [row[dimension:] for row in rows]


def padded_slot_sum(coefficients, parents, root, selected, times, inverse):
    dimension = len(parents)
    free = [j for j, parent in enumerate(parents) if parent not in selected]
    assert len(free) >= len(selected)
    nodes, values = [], []
    sparse_calls = 0
    for t in range(2 * len(selected) + 1):
        perturbed = [row[:] for row in coefficients]
        for child, slot in zip(selected, free):
            perturbed[child][slot] ^= t
        groups = []
        for child in selected:
            coordinates = [[int(i == j) for i in range(dimension)]
                           for j, parent in enumerate(parents) if parent == child]
            diagonal = [value if parent != child else 0
                        for value, parent in zip(perturbed[child], parents)]
            groups.append([*coordinates, diagonal])
        forms = [form for group in groups for form in group]
        basis = inverse_basis(forms, dimension, times, inverse)
        if basis is None:
            continue
        scale, transform = basis
        blocks = [list(product((0, 1), repeat=len(group)))[1:] for group in groups]
        blocks.extend([[(0,), (1,)]] * (dimension - len(forms)))
        value = 0
        sparse = 0
        for point in product(*blocks):
            bits = [bit for block in point for bit in block]
            labels = [reduce(xor, (entry for bit, entry in zip(bits, row) if bit), 0)
                      for row in transform]
            value ^= slot_det(perturbed, parents, root, labels, times, inverse)
            sparse += 1
        assert sparse == reduce(lambda a, b: a * len(b), blocks, 1)
        sparse_calls += sparse
        value = times[scale][value]
        if t == 0:
            return value, sparse_calls, False

        nodes.append(t)
        values.append(value)
        if len(nodes) > len(selected):
            break
    assert len(nodes) == len(selected) + 1
    result = 0
    for a, value in zip(nodes, values):
        for b in nodes:
            if a != b:
                value = times[value][times[b][inverse[a ^ b]]]
        result ^= value
    return result, sparse_calls, True


def check_slots(q, times, inverse):
    rng = Random(q + 1406)
    checks = nonzero = dense_calls = dense_unpadded = pruned_unpadded = pruned_calls = interpolated = 0
    for n in range(3, 8):
        root = n - 1
        profiles = sorted(small_leaf_profiles(n, root, True, 3))
        for profile in rng.sample(profiles, min(len(profiles), 12)):
            parents = [parent for parent, count in enumerate(profile) for _ in range(count)]
            for family in ("dense", "sparse", "one", "zero"):
                weights = graph(n, True, family, q, rng)
                coefficients = [
                    [rng.randrange(1, q) if weights[parent][child] else 0 for parent in parents]
                    for child in range(n)
                ]
                selected = []
                capacity = n - 1
                for v in sorted(range(n - 1), key=lambda v: profile[v] == 0):
                    size = profile[v] + 1
                    if size <= capacity:
                        selected.append(v)
                        capacity -= size
                expected = slot_brute(coefficients, parents, root, times)
                dense = reduce(xor, (
                    slot_det(coefficients, parents, root, point, times, inverse)
                    for point in product((0, 1), repeat=n - 1)
                ), 0)
                actual, evaluations, used_padding = padded_slot_sum(
                    coefficients, parents, root, selected, times, inverse
                )
                assert actual == dense == expected, (q, n, profile, family, selected)
                checks += 1
                nonzero += actual != 0
                dense_calls += 2 ** (n - 1)
                if not used_padding:
                    dense_unpadded += 2 ** (n - 1)
                    pruned_unpadded += evaluations
                pruned_calls += evaluations
                interpolated += used_padding
    print(f"GF({q}) split slots: {checks} checks ({nonzero} nonzero), "
          f"{dense_calls} dense calls, {pruned_calls} pruned calls "
          f"({dense_unpadded} dense to {pruned_unpadded} pruned at unpadded inputs), "
          f"{interpolated} interpolations",
          flush=True)


def graph(n, directed, family, q, rng):
    weights = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n) if directed else range(i + 1, n):
            if i == j:
                continue
            if family == "one":
                edge = int(j == i + 1)
                value = edge * rng.randrange(1, q)
            elif family == "zero":
                value = 0
            elif family == "sparse" and rng.randrange(2):
                value = 0
            else:
                value = rng.randrange(1, q)
            weights[i][j] = value
            if not directed:
                weights[j][i] = value
    return weights


def main():
    rng = Random(1405)
    for q in (16, 256):
        times, inverse = arithmetic(q)
        for directed in (True, False):
            cases = leaf_checks = leaf_nonzero = degree_checks = degree_nonzero = 0
            for n in range(1, 8):
                for family in ("dense", "sparse", "one", "zero"):
                    weights = graph(n, directed, family, q, rng)
                    for root in range(n) if directed and n <= 4 else {0, n - 1}:
                        cases += 1
                        by_leaves, by_degree = brute(weights, root, directed, times)
                        for leaves in subsets(range(n)):
                            actual = exact_leaves(weights, leaves, root, directed, times, inverse)
                            assert actual == by_leaves.get(leaves, 0), (q, directed, n, root, leaves)
                            leaf_checks += 1
                            leaf_nonzero += actual != 0

                        totals = {}
                        limit = 3
                        profiles = set(small_leaf_profiles(n, root, directed, limit))
                        assert all(profile in profiles for profile in by_degree
                                   if profile.count(int(not directed)) <= limit)
                        for profile in sorted(profiles):
                            actual = degree_sum(weights, root, directed, profile, times, inverse)
                            assert actual == by_degree.get(profile, 0), (q, directed, n, root, profile)
                            degree_checks += 1
                            degree_nonzero += actual != 0
                            leaves = frozenset(v for v, d in enumerate(profile) if d == int(not directed))
                            totals[leaves] = totals.get(leaves, 0) ^ actual
                        assert all(totals.get(leaves, 0) == value
                                   for leaves, value in by_leaves.items() if len(leaves) <= limit)
            mode = "directed" if directed else "undirected"
            print(f"GF({q}) {mode}: {cases} cases, {leaf_checks} exact leaf sets "
                  f"({leaf_nonzero} nonzero), {degree_checks} profiles ({degree_nonzero} nonzero)",
                  flush=True)
        check_slots(q, times, inverse)


if __name__ == "__main__":
    main()
