#!/usr/bin/env python3
"""Exclude the quadratic-first P* branch, including delayed first gains."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

from verify_pstar_first_jet import (jet_seeds, possible_first_gains, preimage, tagged_image)
from verify_pstar_high_feedback import high_projection
from verify_pstar_histories import pivots, reduce_by, reverse, substitute_table, target_data, translate
from verify_restrictions import combine_images, span


def complement_rows(old, targets):
    rows = []
    for target in targets:
        if reduce_by(target, pivots([*old, *rows])):
            rows.append(target)
    assert len(rows) == 4
    return rows


def check_rank_one_collisions(x, affine, capacity, jets):
    old = pivots([*affine, *capacity])
    higher = high_projection(x, 3)
    linears = span(x)
    groups = defaultdict(list)
    for ell in linears[1:]:
        columns = [reduce_by(ell & variable, old) for variable in x]
        for colour in span(capacity)[1:]:
            g = ell & colour
            if high := higher(g):
                groups[high].append((ell, g, columns))
    assert len(groups) == 59256
    # Use all fifteen missing target cosets, not only the expected three.
    _, _, _, _, targets = target_data()
    escapes = span(complement_rows(list(old.values()), targets))[1:]
    jet_rows = {word: combine_images(word, targets) for word in jets}
    old_post_jet = {word: pivots([*affine, *capacity, row]) for word, row in jet_rows.items()}
    known_states = {word: {reduce_by(g, old_post_jet[word]) for g in wires.values()}
                    for word, wires in jets.items()}
    found = defaultdict(set)
    counts = Counter()
    pairs = 0
    for group in groups.values():
        for left, right in combinations_with_replacement(group, 2):
            pairs += 1
            difference = reduce_by(left[1] ^ right[1], old)
            image = pivots([*left[2], *right[2]])
            for escape in escapes:
                if reduce_by(difference ^ reduce_by(escape, old), image):
                    continue
                word, = [word for word, jet in jet_rows.items() if reduce_by(jet ^ escape, old) == 0]
                counts[word] += 1
                for (ell, g, a), (other, h, b) in ((left, right), (right, left)):
                    tagged, _ = tagged_image((col, 1 << i) for i, col in enumerate(b))
                    goal = reduce_by(g ^ h ^ jet_rows[word], old)
                    for m, linear in enumerate(linears):
                        other_m = preimage(goal ^ combine_images(m, a), tagged)
                        if other_m is None:
                            continue
                        first = g ^ (ell & linear)
                        second = h ^ (other & linears[other_m])
                        assert reduce_by(first ^ second ^ jet_rows[word], old) == 0
                        found[word].add(reduce_by(first, old_post_jet[word]))
    assert pairs == 74592 and counts == {2: 6, 84: 6, 126: 6}
    assert dict(found) == known_states
    print("Rank-one colour on both products: 74,592 pairs, exactly the 72 checked post-jet states", flush=True)


def aligned_charts(colours):
    x, _, _, _, _ = target_data()
    high4 = high_projection(x, 4)
    families = defaultdict(list)
    families[0].extend((0, c) for c in range(1, 64))
    for a, b in combinations(range(1, 64), 2):
        if a ^ b > b:
            families[high4(colours[a] & colours[b])].append((a, b))
    for quartic, family in families.items():
        for (a, b), (c, d) in combinations_with_replacement(family, 2):
            if not a and not c:
                continue
            shared = ({a, b, a ^ b} & {c, d, c ^ d}) - {0}
            if shared:
                old_a, old_c = {a, b, a ^ b} - {0}, {c, d, c ^ d} - {0}
                b = d = min(shared)
                a, c = min(old_a - {b}, default=0), min(old_c - {d}, default=0)
            yield bool(quartic), a, b, c, d


def check_rank_two_collisions(x, affine, capacity, targets):
    old = pivots([*affine, *capacity])
    higher = high_projection(x, 3)
    colours, linears = span(capacity), span(x)
    target_rows = [reduce_by(t, old) for t in complement_rows(list(old.values()), targets)]
    projected = [[higher(c & v) for v in x] for c in colours]
    counts = Counter()
    for top, a, b, c, d in aligned_charts(colours):
        colour_delta = (colours[a] & colours[b]) ^ (colours[c] & colours[d])
        image = pivots([*projected[b ^ d], *projected[a ^ c]])
        increments, kernel = tagged_image((reduce_by(row, image), 1 << i)
                                         for i, row in enumerate([*projected[d], *projected[c]]))
        first = preimage(reduce_by(higher(colour_delta), image), increments)
        if first is None:
            continue
        counts[top, (a, b) == (c, d)] += 1 << len(kernel)
        for change in span(kernel):
            encoded = first ^ change
            dx, dy = linears[encoded & 1023], linears[encoded >> 10]
            shift = colour_delta ^ (dx & colours[d]) ^ (dy & colours[c]) ^ (dx & dy)
            factors = (colours[b ^ d] ^ dy, colours[a ^ c] ^ dx)
            correction = pivots(reduce_by(factor & term, old) for factor in factors for term in x)
            # Test all nonzero target directions at once by solving for
            # the four coefficient bits modulo the available corrections.
            target_image, neutral = tagged_image((reduce_by(row, correction), 1 << i)
                                                 for i, row in enumerate(target_rows))
            possible = preimage(reduce_by(reduce_by(shift, old), correction), target_image)
            assert possible is None or (possible == 0 and not neutral), (a, b, c, d, encoded, possible)
    assert counts[True, False] == 2892 and counts[False, False] == 2101632
    print("At least one rank-two colour pair: no target gain in", dict(counts), flush=True)


def check_high_using_first_gain(x, affine, rational, capacity, targets):
    old = [*affine, *capacity]
    old_basis = pivots(old)
    target_rows = complement_rows(old, targets)
    possible = set()
    for y in span(old):
        if y in (0, affine[0]):
            continue
        cut = affine[0] ^ y
        image = pivots(cut & row for row in old)
        _, kernel = tagged_image((reduce_by(cut & row, image), 1 << i)
                                 for i, row in enumerate(target_rows))
        for word in span(kernel)[1:]:
            possible.add((y, reduce_by(combine_images(word, target_rows), old_basis)))
    # All survivors are images of (1+r0, first jet at zero). The
    # substitutions preserve the entire capacity and target spaces.
    expected = set()
    for action in (lambda form: form, reverse, translate):
        rows = [action(1 << i) << shift for shift in (0, 5) for i in range(5)]
        mapping = [sum(((a & row).bit_count() & 1) << i for i, row in enumerate(rows)) for a in range(1024)]
        assert len(set(mapping)) == 1024
        assert all(reduce_by(substitute_table(row, mapping), old_basis) == 0 for row in old)
        target_basis = pivots([*affine, *targets])
        assert all(reduce_by(substitute_table(row, mapping), target_basis) == 0 for row in targets)
        for shift in (0, 1, 32, 33):
            affine_map = [a ^ shift for a in mapping]
            y = substitute_table(affine[0] ^ rational[0], affine_map)
            jet = substitute_table(targets[1], affine_map)
            expected.add((y, reduce_by(jet, old_basis)))
    assert expected == possible and len(expected) == 12
    y = affine[0] ^ rational[0]
    basis = pivots([*old, *(y & row for row in old)])
    goal = reduce_by(targets[1], basis)
    high = high_projection(x, 3)
    source = [*x, *capacity]
    for p in span(source):
        image, kernel = tagged_image((reduce_by(y & p & q, basis), p & q) for q in source)
        candidate = preimage(goal, image)
        assert candidate is None or (not high(candidate) and not any(high(g) for g in kernel))
    print("High-using first gain: all 12 absorption factors excluded via the same exact orbit", flush=True)


def main():
    x, affine, rational, capacity, targets = target_data()
    original, exact, collisions, old, words, _ = possible_first_gains()
    jets = jet_seeds(original, exact, collisions, old, words)
    check_rank_one_collisions(x, affine, capacity, jets)
    check_high_using_first_gain(x, affine, rational, capacity, targets)
    check_rank_two_collisions(x, affine, capacity, targets)
    print("Quadratic-first P* closed given the checked post-jet states", flush=True)


if __name__ == "__main__":
    main()
