"""Compare matched upper-bound catalogues for full binary polynomial products."""

import argparse
import csv
from pathlib import Path
from functools import cache

from linear_circuit import Circuit

DATA = Path(__file__).with_name("published_gates.csv")


def anchors(path=DATA):
    with path.open(newline="") as source:
        return [(int(n), int(cost), ref) for n, cost, ref in list(csv.reader(source))[1:]]


@cache
def verified_overhead(n):
    folder = DATA.parent / "circuits"
    inputs = "jet8" if n == 8 else f"nist{n}"
    outputs = "jet8" if n == 8 else f"reduced{n}"
    t = len(Circuit.read(folder / f"{inputs}-T.xor").gates)
    r = len(Circuit.read(folder / f"{outputs}-R.xor").gates)
    e = len(Circuit.read(folder / f"{outputs}-E.xor").gates)
    return 2*t + e, r - e


def catalogue(limit, improved):
    rules = [[] for _ in range(limit+1)]

    def add(n, name, children, overhead):
        if n <= limit and all(0 < child < n for child, _ in children):
            rules[n].append((name, children, overhead))

    for n in range(2, limit+1):
        add(n, "schoolbook step", [(n-1, 1)], 4*(n-1))
    for m in range(1, limit//2+2):
        for k, r, a, b in (
            (2, 3, 7, -3), (3, 6, 18, -6), (4, 9, 34, -12), (5, 13, 54, -19),
            (6, 17, 83, -26),
            (7, 22, 106, -31),
            (8, 26, 147, -40),
        ):
            if improved and k in (6, 7, 8):
                a, b = verified_overhead(k)
            add(k*m, f"{k}-way m={m}", [(m, r)], a*m+b)
        add(2*m-1, f"2-way uneven m={m}", [(m, 2), (m-1, 1)], 7*m-8)
        add(2*m-2, f"2-way uneven-2 m={m}", [(m, 2), (m-2, 1)], 7*m-16)
        add(4*m, f"4-way mixed m={m}", [(2*m, 1), (m, 6)], 27*m-8)
        add(4*m-1, f"4-way mixed uneven m={m}", [(2*m, 1), (m, 5), (m-1, 1)], 27*m-18)
        add(4*m-2, f"4-way mixed uneven-2 m={m}", [(2*m, 1), (m, 5), (m-2, 1)], 27*m-34)
        add(5*m-1, f"5-way uneven m={m}", [(m, 12), (m-1, 1)], 55*m-26)
        add(3*m, f"3-way interpolation m={m}", [(m, 3), (m+2, 2)], 35*m-21)
        add(3*m-1, f"3-way interpolation uneven m={m}",
            [(m, 2), (m-1, 1), (m+1, 2)], 35*m-26)
        add(3*m-2, f"3-way interpolation uneven-2 m={m}",
            [(m, 2), (m-2, 1), (m+1, 2)], 35*m-36)
    return rules


def best_bounds(limit, source, improved):
    costs = [0] + [2*n*n-2*n+1 for n in range(1, limit+1)]
    chosen = ["", "one AND", *(["schoolbook"]*(limit-1))]
    for n, cost, name in source:
        if n <= limit and cost < costs[n]:
            costs[n], chosen[n] = cost, name
    rules = catalogue(limit, improved)
    changed = True
    while changed:
        changed = False
        for n in range(2, limit+1):
            for name, children, overhead in rules[n]:
                cost = overhead + sum(costs[child]*mult for child, mult in children)
                if cost < costs[n]:
                    costs[n], chosen[n], changed = cost, name, True
        # Zero-padding larger inputs is free. Alternate with the forward sweep.
        for n in range(limit-1, 0, -1):
            if costs[n+1] < costs[n]:
                costs[n], chosen[n], changed = costs[n+1], f"pad to {n+1}", True
    return costs, chosen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=512)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("positive limit required")
    source = anchors()
    old, old_rule = best_bounds(args.limit, source, False)
    better, better_rule = best_bounds(args.limit, source, True)
    differences = [i for i in range(1, args.limit+1) if better[i] < old[i]]
    assert all(better[i] <= old[i] for i in range(args.limit+1))
    print(f"improved={(len(differences))}/{args.limit} "
          f"max_savings={max(old[i]-better[i] for i in range(1, args.limit+1))}")
    published = {}
    for n, cost, _ in source:
        published[n] = min(published.get(n, cost), cost)
    public_range = [n for n in published if n <= args.limit]
    improved_public = [n for n in sorted(public_range)
                       if better[n] < min(published[n], old[n])]
    print(f"improved_at_published_sizes={len(improved_public)}/{len(public_range)} "
          f"sizes={improved_public}")
    for n in (6, 7, 8, 28, 42, 64, 72, 84, 96, 128, 231, 256, 414, 512):
        if n <= args.limit:
            print(n, published.get(n, ""), old[n], better[n], better_rule[n], sep="\t")
    if args.output:
        with args.output.open("w", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(("n", "published_at_n", "baseline", "improved", "baseline_rule", "improved_rule"))
            for n in range(1, args.limit+1):
                writer.writerow((n, published.get(n, ""), old[n], better[n], old_rule[n], better_rule[n]))


if __name__ == "__main__":
    main()
