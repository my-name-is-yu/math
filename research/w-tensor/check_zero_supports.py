"""Test zero-contraction constraints on the existing direction tables.

It checks the stated necessary constraints for the enumerated tables. Unlisted direction counts are outside the check.
"""

from collections import Counter
from itertools import combinations

from count_directions import candidates, canonical_table


def partition_terms(table):
    """Represent term sets as bit masks without assigning coordinates."""
    cells = {}
    index = 0
    for i, row in enumerate(table):
        for j, count in enumerate(row):
            cells[i, j] = ((1 << count) - 1) << index
            index += count
    all_terms = (1 << index) - 1
    supports = {
        (i, j): all_terms ^ sum(mask for (p, q), mask in cells.items() if p == i or q == j)
        for i, j in cells
    }
    return all_terms, supports


def terms(mask):
    return tuple(1 << i for i in range(mask.bit_length()) if mask & (1 << i))


def subset_of_tight(mask, tight):
    return any(mask & support == mask for support in tight)


def small_circuit_excluded(subset, tight):
    if subset_of_tight(sum(subset), tight):
        return True
    if len(subset) == 3:
        # Three elements in a circuit are on a Segre line, incompatible
        # with even one pair occurring together in a minimum decomposition.
        return any(subset_of_tight(a | b, tight) for a, b in combinations(subset, 2))
    return False


def fixed_modes(zero, tight):
    """Return an obstruction, or a lower bound on common e0 modes."""
    n = zero.bit_count()
    if n == 0:
        return 0
    if n == 1 or (n <= 3 and small_circuit_excluded(terms(zero), tight)):
        return None

    # A direct-sum splitting of a full-support relation would contain a
    # dependent part of size at most half the support. For n ≤ 7, it is
    # enough to rule out circuits of length two or three.
    if n > 7:
        return 0
    indices = terms(zero)
    for size in range(2, n // 2 + 1):
        if any(not small_circuit_excluded(subset, tight) for subset in combinations(indices, size)):
            return 0
    # Lovitz–Petrov then forces at most n - 2 varying binary modes. A
    # tight support intersecting in three or more fixes the common value.
    return 8 - n if any((zero & support).bit_count() >= 3 for support in tight) else 0


def constant_assignments(obligations, mode_count=6):
    """Assign certified common e0 positions, allowing arbitrary further zeros."""
    if not obligations:
        yield (0,) * mode_count
        return
    zero, count = obligations[0]
    for rest in constant_assignments(obligations[1:], mode_count):
        for group in combinations(range(mode_count), count):
            masks = tuple(mask | zero if mode in group else mask for mode, mask in enumerate(rest))
            yield masks


def test_table(table, exceptional):
    all_terms, rectangle = partition_terms(table)
    nonzero = tuple(mask for pair, mask in rectangle.items() if pair not in exceptional)
    if any(mask.bit_count() < 8 for mask in nonzero):
        return "count"
    tight = tuple(mask for mask in nonzero if mask.bit_count() == 8)

    obligations = []
    for pair in exceptional:
        zero = rectangle[pair]
        required = fixed_modes(zero, tight)
        if required is None:
            return "zero relation"
        if required:
            obligations.append((zero, required))

    for masks in constant_assignments(obligations):
        # On one W leg, e1* leaves I2 ⊗ W, or just W after both I2 legs.
        if any((all_terms ^ mask).bit_count() < 6 for mask in masks):
            continue
        if any((support & ~mask).bit_count() < 3 for mask in masks for support in nonzero):
            continue
        # On one leg in each W triple, the target remaining matrix is I2.
        if any(
            (all_terms & ~(left | right)).bit_count() < 2
            or any(not (support & ~(left | right)) for support in nonzero)
            for left in masks[:3] for right in masks[3:]
        ):
            continue
        return "survives"
    return "fixed modes"


def exceptional_matchings(table):
    """List all actual diagonal subsets consistent with the table."""
    _, supports = partition_terms(table)
    diagonal = tuple((i, i) for i in range(len(table)))
    forced = frozenset(pair for pair in diagonal if supports[pair].bit_count() < 8)
    optional = tuple(pair for pair in diagonal if pair not in forced)
    for size in range(len(optional) + 1):
        for extra in combinations(optional, size):
            yield forced.union(extra)


def verify_three_by_four():
    table = ((0, 2, 2, 1), (2, 0, 2, 1), (2, 2, 0, 1))
    all_terms, rectangle = partition_terms(table)
    exceptional = {(i, i) for i in range(3)}
    zero = tuple(rectangle[i, i] for i in range(3))
    tight = tuple(mask for pair, mask in rectangle.items() if pair not in exceptional)
    assert all(mask.bit_count() == 8 for mask in tight)
    assert all(mask.bit_count() == 6 and fixed_modes(mask, tight) == 2 for mask in zero)
    assert all((a | b).bit_count() == 11 for a, b in combinations(zero, 2))
    obligations = tuple((mask, 2) for mask in zero)
    counts = Counter()
    for masks in constant_assignments(obligations):
        if any((all_terms ^ mask).bit_count() < 6 for mask in masks):
            continue
        assert set(masks) == set(zero)
        assert all(masks.count(mask) == 2 for mask in zero)
        cross = sum(mask in masks[:3] and mask in masks[3:] for mask in zero)
        counts[cross] += 1
    # The structural proof handles these two partition types.
    assert counts == {1: 54, 3: 36}
    print(f"3×4 labelled mode assignments by number of cross pairs: {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    verify_three_by_four()
    tables = {canonical_table(table) for table in candidates(4, 4)}
    counts = Counter()
    table_counts = Counter()
    for table in tables:
        answers = [test_table(table, exceptional) for exceptional in exceptional_matchings(table)]
        counts.update(answers)
        if "survives" in answers:
            table_counts["survives"] += 1
        else:
            table_counts["excluded"] += 1
    print(f"4×4 tables: {dict(sorted(table_counts.items()))}")
    print(f"4×4 table/actual matching pairs: {dict(sorted(counts.items()))}")
