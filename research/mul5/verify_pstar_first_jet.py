#!/usr/bin/env python3
"""Close the high-first P* branch when a target gate intervenes."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor

from verify_morse import matrix_rank, xor
from verify_pstar_high_feedback import high_projection
from verify_pstar_histories import (first_target_gain, pivots, reduce_by, reverse, substitute_table,
                                    target_data, translate)
from verify_pstar_return import cubic_patterns, quartic_increments, rational_coordinates
from verify_restrictions import combine_images, span


def tagged_image(columns):
    image, kernel = {}, []
    for row, tag in columns:
        for pivot, (basis_row, basis_tag) in image.items():
            if row >> pivot & 1:
                row ^= basis_row
                tag ^= basis_tag
        if row:
            image[row.bit_length() - 1] = (row, tag)
        else:
            kernel.append(tag)
    return image, kernel


def preimage(row, image):
    tag = 0
    for pivot, (basis_row, basis_tag) in image.items():
        if row >> pivot & 1:
            row ^= basis_row
            tag ^= basis_tag
    return None if row else tag


def target_words(targets, basis, normal_word):
    _, kernel = tagged_image((reduce_by(row, basis), 1 << i) for i, row in enumerate(targets))
    return {normal_word(word) for word in span(kernel)}


def possible_first_gains():
    space, original, exact = rational_coordinates()
    targets = space.targets
    words = span(targets)
    rational = (targets[0], xor(targets), targets[-1])
    rational_space = pivots(rational)
    labels = {}
    for mask, row in enumerate(words):
        labels.setdefault(reduce_by(row, rational_space), mask)

    def normalize(mask):
        return labels[reduce_by(words[mask], rational_space)]

    for _, _, dx, dy in quartic_increments():
        # dx*dy also lies in the same span, so no separate affine shift.
        lift = pivots([*rational, *exact[dx], *exact[dy]])
        assert target_words(targets, lift, normalize) == {0}
    collisions = defaultdict(set)
    for (c, ell), (other, ell_prime) in cubic_patterns():
        rows = pivots([*rational, *exact[ell], *exact[ell_prime]])
        gained = target_words(targets, rows, normalize) - {0}
        if gained:
            assert c == other and c.bit_count() == 1
            word, = gained
            collisions[word].add((c, ell, ell_prime))
    assert {word: len(pairs) for word, pairs in collisions.items()} == {2: 6, 84: 6, 126: 6}
    print("First target gain from quadratic factors: 18 pairs, all rational first jets", flush=True)
    return original, exact, collisions, rational_space, words, normalize


def rule_out_first_gain_using_high(normalize):
    variables, affine, rational, _, targets = target_data()
    old = [*affine, *rational]
    lower_factors = []
    for mask, y in enumerate(span(old)):
        if y in (0, affine[0]):
            continue
        cut = affine[0] ^ y
        basis = pivots(cut & row for row in affine)
        words = target_words([cut & row for row in targets], basis, normalize) - {0}
        if words:
            word, = words
            lower_factors.append((mask, y, word))
    assert Counter(word for _, _, word in lower_factors) == {2: 4, 84: 4, 126: 4}
    q_basis = [*variables, *rational]
    factors = span(q_basis)
    high = high_projection(variables, 3)
    for _, y, word in lower_factors:
        basis = pivots([*old, *(y & row for row in old)])
        goal = reduce_by(combine_images(word, targets), basis)
        for p in factors:
            products = [p & q for q in q_basis]
            image, kernel = tagged_image((reduce_by(y & g, basis), g) for g in products)
            candidate = preimage(goal, image)
            assert candidate is None or (not high(candidate) and not any(high(g) for g in kernel))
    print("First target gain reusing a high factor: none, after 12 absorption candidates", flush=True)


def jet_seeds(original, exact, collisions, rational_space, words):
    x, affine, rational, _, targets = target_data()
    linears = span(x)
    rational_truths = span(rational)
    result = defaultdict(dict)
    verified = Counter()
    for word, pairs in collisions.items():
        jet = combine_images(word, targets)
        old = pivots([*affine, *rational])
        state = pivots([*affine, *rational, jet])
        for colour, left, right in sorted(pairs):
            for ell, other in ((left, right), (right, left)):
                image, _ = tagged_image((reduce_by(row, rational_space), 1 << i)
                                        for i, row in enumerate(exact[other]))
                r = rational_truths[colour]
                for m in range(1024):
                    desired = combine_images(m, exact[ell]) ^ words[word]
                    other_m = preimage(reduce_by(desired, rational_space), image)
                    if other_m is None:
                        continue
                    g = linears[original[ell]] & (r ^ linears[original[m]])
                    h = linears[original[other]] & (r ^ linears[original[other_m]])
                    assert reduce_by(g ^ h ^ jet, old) == 0
                    result[word].setdefault(reduce_by(g, state), g)
                    verified[word] += 1
    assert verified == {2: 96, 84: 96, 126: 96}
    assert {word: len(rows) for word, rows in result.items()} == {2: 24, 84: 24, 126: 24}
    return result


def verify_jet_symmetry(seeds):
    _, affine, rational, capacity, targets = target_data()
    target_basis = pivots([*affine, *targets])
    capacity_basis = pivots([*affine, *capacity])
    for action, word in ((reverse, 126), (translate, 84)):
        rows = [action(1 << i) << shift for shift in (0, 5) for i in range(5)]
        mapping = [sum(((assignment & row).bit_count() & 1) << i for i, row in enumerate(rows))
                   for assignment in range(1024)]
        assert len(set(mapping)) == 1024
        assert all(reduce_by(substitute_table(row, mapping), target_basis) == 0 for row in targets)
        assert all(reduce_by(substitute_table(row, mapping), capacity_basis) == 0 for row in capacity)
        state = pivots([*affine, *rational, combine_images(word, targets)])
        assert reduce_by(substitute_table(targets[1], mapping), state) == 0
        assert {reduce_by(substitute_table(row, mapping), state) for row in seeds[2].values()} == set(seeds[word])


def check_jet_closure(entry):
    g, with_pstar = entry
    _, affine, rational, capacity, targets = target_data()
    # Grant the P* capacity after the first jet, even if the circuit has
    # not yet generated its P* return. It lies in the eventual ambient.
    base = capacity if with_pstar else rational
    extras = [capacity[0], g] if with_pstar else [g]
    wire = [*affine, *base, targets[1], g]
    ambient = [*affine, *targets, *extras]
    assert matrix_rank(wire) == len(wire) and matrix_rank([*ambient, *wire]) == len(ambient)
    while len(wire) < len(ambient):
        step = first_target_gain(wire, ambient)
        if not step:
            break
        wire.append(step[0] & step[1])
    return len(wire) - len(affine) - len(extras)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    original, exact, collisions, rational, words, normalize = possible_first_gains()
    rule_out_first_gain_using_high(normalize)
    seeds = jet_seeds(original, exact, collisions, rational, words)
    verify_jet_symmetry(seeds)
    print("72 literal post-jet states, 24 at place zero", flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        ranks = list(pool.map(check_jet_closure, [(g, False) for g in seeds[2].values()] +
                              [(g, True) for g in seeds[2].values()]))
    assert ranks == [4] * 24 + [6] * 24
    print("All 72 post-jet states stop at target rank 4 without a second defect")
    print("All 72 post-jet states stop at target rank 6, including an eventual P* birth")


if __name__ == "__main__":
    main()
