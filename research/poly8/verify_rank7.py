"""Replay the one-sided restriction certificates for ordinary P7 over F2.

The standard-library checker derives every smaller bound from the tensor,
checks each supplied basis exchange, and enumerates all admissible multisets.
It checks the supplied lower bounds. The 22-product upper certificate is
checked separately by verify.py. No Wang table or search executable is used.
"""

import argparse
from collections import Counter
from functools import cache
from pathlib import Path
from time import monotonic


def require(test, message):
    if not test:
        raise ValueError(message)


def extend(pivots, x):
    while x:
        lead = x.bit_length() - 1
        if lead not in pivots:
            pivots[lead] = x
            return True
        x ^= pivots[lead]
    return False


def linear_span(basis):
    values = [0]
    for row in basis:
        values += [v ^ row for v in values]
    return values


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def mask_of(items):
    result = 0
    for value in items:
        if value:
            result |= 1 << value
    return result


def flip(a, degree):
    return sum(((a >> j) & 1) << (degree-j) for j in range(degree+1))


def translate(a, degree):
    result = 0
    for j in range(degree+1):
        if a >> j & 1:
            power = 1
            for _ in range(j):
                power ^= power << 1
            result ^= power
    return result


def multiply(a, b):
    result = 0
    for j in members(b):
        result ^= a << j
    return result


def check_actions():
    for action in (flip, translate):
        for i in range(7):
            for j in range(7):
                require(multiply(action(1 << i, 6), action(1 << j, 6))
                        == action(1 << (i+j), 12), "action changes the tensor")
        require(all(action(action(a, 6), 6) == a for a in range(128)),
                "action is not invertible")


PERMUTATIONS = [[action(a, 6) for a in range(128)] for action in (flip, translate)]


def images(space):
    seen, pending = {space}, [space]
    while pending:
        values = list(members(pending.pop()))
        for permutation in PERMUTATIONS:
            image = mask_of(permutation[a] for a in values)
            if image not in seen:
                seen.add(image)
                pending.append(image)
    return seen


@cache
def restrictions(k):
    """Enumerate all nontrivial annihilators by extending primal subspaces."""
    spaces = {1}  # includes zero in this temporary representation
    for vector in range(1, 1 << k):
        # Adjoin the new pivot only to subspaces with smaller leading bits.
        pivot = 1 << (vector.bit_length() - 1)
        for old in tuple(s for s in spaces if s.bit_length() <= pivot):
            spaces.add(old | sum(1 << (a ^ vector) for a in members(old)))
    require(len(spaces) == (1, 2, 5, 16, 67, 374, 2825, 29212)[k],
            "subspace enumeration is incomplete")
    hyperplanes = [mask_of(a for a in range(1, 1 << k) if (u & a).bit_count() % 2 == 0)
                   for u in range(1 << k)]
    result = []
    for space in spaces:
        primal = space-1
        if primal == hyperplanes[0]:
            continue
        dual = mask_of(u for u in range(1, 1 << k) if primal & ~hyperplanes[u] == 0)
        result.append((list(members(primal)), dual))
    return result


def basic_bound(space):
    vectors = list(members(space))
    products = {}
    for a in vectors:
        for j in range(7):
            extend(products, a << j)
    # Each coordinate is active on two of the three nonzero inputs of a plane.
    # Every nonzero input gives an injective map on seven right coefficients.
    return max(len(products), 11 if len(vectors) == 3 else 0)


def forced_forms(basis, matrices):
    k = len(basis)
    output_slices = {}
    for out in range(13):
        slice_matrix = 0
        for i, a in enumerate(basis):
            for j in range(7):
                if ((a << j) >> out) & 1:
                    slice_matrix |= 1 << (7*i+j)
        extend(output_slices, slice_matrix)
    independent = {}
    forms = []
    for matrix in matrices:
        require(0 < matrix < 1 << (7*k), "invalid forced matrix")
        chunks = [(matrix >> (7*i)) & 127 for i in range(k)]
        require(len(set(chunks)-{0}) == 1, "forced matrix is not rank one")
        require(not extend(output_slices.copy(), matrix), "forced matrix outside the output span")
        require(extend(independent, matrix), "dependent forced matrices")
        forms.append(sum((x != 0) << i for i, x in enumerate(chunks)))
    return forms


def profiles_exist(k, budget, fixed, capacities):
    """Independent descending search. Each occupancy is computed on the chosen slots."""
    remaining = budget-len(fixed)
    if remaining < 0:
        return False, 0
    # Turn each form into at most its point capacity many labelled slots.
    # Searching all their subsets also covers every multiset of forms.
    free = {}
    for mask, cap in capacities:
        cap -= sum((mask >> u) & 1 for u in fixed)
        if cap < 0:
            return False, 0
        free[mask] = cap
    slot_masks = [0] * (1 << k)
    total = 0
    for u in range(1, 1 << k):
        count = min(free[1 << u], remaining)
        slot_masks[u] = ((1 << count)-1) << total
        total += count
    allowed = (1 << total)-1
    incidence = [[] for _ in range(total)]
    for mask, cap in free.items():
        slots = 0
        for u in members(mask):
            slots |= slot_masks[u]
        if slots.bit_count() <= cap or cap >= remaining:
            continue
        if cap == 0:
            allowed &= ~slots
        else:
            for j in members(slots):
                incidence[j].append((slots, cap))
    nodes = 0

    def visit(chosen, choices, need):
        nonlocal nodes
        nodes += 1
        if need == 0:
            return True
        while choices.bit_count() >= need:
            j = choices.bit_length()-1
            flag = 1 << j
            choices ^= flag
            selected = chosen | flag
            next_choices = choices
            for slots, cap in incidence[j]:
                n = (slots & selected).bit_count()
                if n > cap:
                    break
                if n == cap:
                    next_choices &= ~slots
            else:
                if visit(selected, next_choices, need-1):
                    return True
        return False

    result = visit(0, allowed, remaining)
    return result, nodes


def replay(path, mutation_test=False):
    check_actions()
    levels = {}
    counts, nodes = Counter(), Counter()
    root_caps = None
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith("#"):
            continue
        bound_field, basis_field, points_field = line.split("|")
        bound = int(bound_field)
        basis = [int(x, 16) for x in basis_field.split()]
        points = [int(x, 16) for x in points_field.split()]
        k = len(basis)
        coords = linear_span(basis)
        require(1 <= k <= 7 and all(0 < x < 128 for x in basis)
                and len(set(coords)) == 1 << k, f"invalid domain at line {number}")
        require(1 <= bound <= 7*k, f"bound outside the ambient dimension at line {number}")
        fixed = forced_forms(basis, points)
        caps = []
        for small, dual in restrictions(k):
            sub = mask_of(coords[a] for a in small)
            if sub not in levels:
                levels[sub] = basic_bound(sub)
            caps.append((dual, bound-1-levels[sub]))
        possible, visits = profiles_exist(k, bound-1, fixed, caps)
        require(not possible, f"admissible profile at line {number}, bound {bound}")
        nodes[k] += visits
        counts[k] += 1
        for image in images(mask_of(coords)):
            levels[image] = max(bound, levels.get(image, 0))
        if k == 7:
            root_caps = {m.bit_length()-1: c for m,c in caps if m.bit_count()==1}
    require(levels.get((1 << 128)-2, 0) >= 20 and root_caps is not None,
            "missing seven-term conclusion")
    if mutation_test:
        # Known rank-one product of a one-dimensional domain cannot be
        # certified as independent twice; test the basis-exchange boundary.
        try:
            forced_forms([1], [1,1])
        except ValueError:
            pass
        else:
            raise ValueError("repeated forced product accepted")
        possible, _ = profiles_exist(2, 3, [1], [(2,1), (4,1), (8,1), (14,3)])
        require(possible, "positive profile control failed")
    print("verified restriction representatives:", dict(sorted(counts.items())))
    print("descending search nodes:", dict(sorted(nodes.items())))
    print("point capacities at the final excluded budget:", dict(Counter(root_caps.values())))
    print("P7 general bilinear rank >=", levels[(1 << 128)-2])
    return levels


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    start = monotonic()
    replay(args.certificate, args.self_test)
    print(f"elapsed {monotonic()-start:.1f} seconds")
