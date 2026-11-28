"""Bounded split-augmented flip walks on binary convolution schemes."""

import argparse
from collections import defaultdict
from pathlib import Path
from random import Random

from crt_seed import bits, certificate
from symmetries import orbit
from verify import coefficient_errors, read_terms
from verify_extensions import bit_vector


def karatsuba(n):
    forms = [1]
    width = 1
    while width < n:
        forms = [form for old in forms for form in (old, old << width, old | (old << width))]
        width *= 2
    return list(certificate(n, [(form, form) for form in forms]))


def reduce_terms(terms):
    """Perform all reductions by merging two products with two equal axes."""
    terms[:] = [term for term in terms if all(term)]
    while True:
        for axis in range(3):
            other = [i for i in range(3) if i != axis]
            seen = {}
            for i, term in enumerate(terms):
                key = (term[other[0]], term[other[1]])
                if key in seen:
                    j = seen[key]
                    updated = list(terms[j])
                    updated[axis] ^= term[axis]
                    terms.pop(i)
                    if updated[axis]:
                        terms[j] = tuple(updated)
                    else:
                        terms.pop(j)
                    break
                seen[key] = i
            else:
                continue
            break
        else:
            return


def flip(terms, axis, i, j):
    b, c = (axis+1) % 3, (axis+2) % 3
    first, second = list(terms[i]), list(terms[j])
    first[b] ^= second[b]
    second[c] ^= first[c]
    terms[i], terms[j] = tuple(first), tuple(second)


def choose_flip(terms, random):
    choices = []
    for axis in range(3):
        bins = defaultdict(list)
        for i, term in enumerate(terms):
            bins[term[axis]].append(i)
        choices.extend((axis, indices) for indices in bins.values() if len(indices) > 1)
    if not choices:
        return None
    axis, indices = random.choice(choices)
    return axis, *random.sample(indices, 2)


def split_and_flip(terms, random):
    axis = random.randrange(3)
    i, j = random.sample(range(len(terms)), 2)
    if terms[i][axis] == terms[j][axis]:
        flip(terms, axis, i, j)
        return
    # Force a flip across the split by choosing the extra factor from term j.
    added = list(terms[i])
    remainder = list(terms[i])
    added[axis] = terms[j][axis]
    remainder[axis] ^= added[axis]
    terms[i] = tuple(remainder)
    terms.append(tuple(added))
    flip(terms, axis, len(terms)-1, j)


def save(path, n, terms):
    rows = [(bits(a, n), bits(b, n), bits(c, 2*n-1)) for a, b, c in terms]
    if coefficient_errors(n, rows):
        raise RuntimeError("flip walk produced an invalid decomposition")
    path.write_text(f"{n} {len(terms)}\n" + "".join(" ".join(row) + "\n" for row in rows))


def run(n, initial, steps, cap, random, output, sample):
    current, best = initial[:], initial[:]
    visited_at_best = set()
    sampled_orbits = set()
    for step in range(1, steps+1):
        move = choose_flip(current, random)
        if len(current) < cap and (move is None or random.randrange(16) == 0):
            split_and_flip(current, random)
        elif move is not None:
            flip(current, *move)
        else:
            current = best[:]
            continue
        reduce_terms(current)
        if len(current) < len(best):
            best = current[:]
            visited_at_best.clear()
            sampled_orbits.clear()
            save(output, n, best)
            print(f"step={step} best={len(best)}", flush=True)
        if len(current) == len(best):
            key = tuple(sorted(current))
            if key not in visited_at_best:
                visited_at_best.add(key)
                if len(current) <= 26 and len(sampled_orbits) < sample:
                    representative = min(orbit(n, current))
                    if representative not in sampled_orbits:
                        sampled_orbits.add(representative)
                        path = output.with_name(f"{output.stem}-sample{len(sampled_orbits)}.txt")
                        save(path, n, representative)
        if step % 512 == 0 or len(current) > cap:
            current = best[:]
    print(f"steps={steps} best={len(best)} distinct_best_states={len(visited_at_best)} "
          f"saved_orbits={len(sampled_orbits)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--steps", type=int, default=50_000)
    parser.add_argument("--rng", type=int, default=0)
    parser.add_argument("--extra", type=int, default=2)
    parser.add_argument("--sample", type=int, default=0)
    args = parser.parse_args()
    if args.steps < 1 or args.extra < 0 or args.sample < 0:
        parser.error("steps must be positive and other limits nonnegative")
    n, terms = read_terms(args.seed)
    if coefficient_errors(n, terms):
        raise ValueError("invalid seed")
    initial = [tuple(map(bit_vector, row)) for row in terms]
    run(n, initial, args.steps, len(initial)+args.extra, Random(args.rng), args.output, args.sample)


if __name__ == "__main__":
    main()
