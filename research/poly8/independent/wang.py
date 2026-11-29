"""Certify the six-term restriction table from its claimed numbers alone."""
import argparse
import ast
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "proofs/wang/cert_full_q02_n06.pb.txt"


def elements(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def pack(values):
    return sum(1 << v for v in values)


def span(rows):
    vectors = {0}
    for row in rows:
        vectors |= {row ^ v for v in vectors}
    return pack(vectors)


def all_spaces():
    """Grow spaces of coefficient forms, with their actual members as keys."""
    level = {1}
    result = set()
    while level:
        result.update(level)
        next_level = set()
        for space in level:
            members = tuple(elements(space))
            unseen = set(range(64)) - set(members)
            while unseen:
                x = min(unseen)
                other_coset = {x ^ v for v in members}
                next_level.add(space | pack(other_coset))
                unseen -= other_coset
        level = next_level
    return result


def polynomial_product(a, b):
    product = 0
    for i in elements(a):
        product ^= b << i
    return product


def act(a, degree, reverse):
    result = 0
    for i in elements(a):
        if reverse:
            result ^= 1 << (degree - i)
        else:
            # In characteristic two the odd entries of row i of Pascal's
            # triangle are exactly the submasks of i.
            result ^= pack(j for j in range(i + 1) if j & i == j)
    return result


def symmetry_group():
    identity = tuple(range(64))
    generators = []
    for reverse in (False, True):
        images = tuple(act(v, 5, reverse) for v in identity)
        if any(images[images[i]] != i for i in identity):
            raise ValueError("non-involution")
        for a in identity:
            for b in identity:
                if polynomial_product(a, b) != polynomial_product(b, a):
                    raise ValueError("swapping the inputs changes their product")
                if polynomial_product(images[a], images[b]) != act(polynomial_product(a, b), 10, reverse):
                    raise ValueError("action fails on polynomial product")
        generators.append(tuple(
            pack(i for i in range(6) if (u & images[1 << i]).bit_count() % 2)
            for u in identity))
    group = {identity}
    frontier = [identity]
    while frontier:
        f = frontier.pop()
        for g in generators:
            gf = tuple(g[f[u]] for u in identity)
            if gf not in group:
                group.add(gf)
                frontier.append(gf)
    if len(group) != 6:
        raise ValueError("expected six polynomial coordinate changes")
    return group


def read_targets():
    # The raw protobuf text is only an index of conjectured numbers. The
    # proof tags, upper bounds, and archived tree are deliberately unused.
    records = TABLE.read_text().split("constrained_tensors {")[1:]
    for record in records:
        match = re.search(r'^  constraints: (".*")$', record, re.M)
        rows = ast.literal_eval("b" + match[1]) if match else b""
        bound = int(re.search(r'^  rank_lower_bound: (\d+)$', record, re.M)[1])
        yield span(rows), bound


def output_dimension(space):
    dual = tuple(elements(space))
    domain = [a for a in range(64) if all((a & u).bit_count() % 2 == 0 for u in dual)]
    return span(a << j for a in domain for j in range(6)).bit_count().bit_length() - 1


def cover_possible(space, larger, budget):
    """Test the complete one-sided multiset problem on V*/space.

    Compress each coset to its least ambient representative. Each further
    restriction kills one slot for each selected form in the indicated set.
    """
    members = tuple(elements(space))
    forms = [u for u in range(1, 64) if u == min(v ^ u for v in members)]
    proper = [(e, budget - lower) for e, lower in larger.items() if e & space == space]
    if any(cap < 0 for _, cap in proper):
        return False, 0
    points = [next(cap for e, cap in proper if e.bit_count() == 2 * len(members) and (e >> u) & 1)
              for u in forms]
    # A shorter decomposition can be padded to the budget with arbitrary
    # nonzero left forms and zero outputs. Distinguishing copies of the
    # same form overcounts some multisets but cannot miss a feasible one.
    slots = [u for u, cap in zip(forms, points) for _ in range(cap)]
    constraints = []
    for e, cap in proper:
        mask = pack(i for i, u in enumerate(slots) if (e >> u) & 1)
        if cap < mask.bit_count():
            constraints.append((mask, cap))
    constraints.sort(key=lambda pair: pair[1])
    by_slot = [[p for p in constraints if (p[0] >> i) & 1] for i in range(len(slots))]
    initial = (1 << len(slots)) - 1
    for mask, cap in constraints:
        if cap == 0:
            initial &= ~mask

    nodes = 0

    def walk(pool, chosen, needed):
        nonlocal nodes
        nodes += 1
        if needed == 0:
            return True
        while pool.bit_count() >= needed:
            slot = pool & -pool
            pool ^= slot
            selected = chosen | slot
            candidates = pool
            for mask, cap in by_slot[slot.bit_length() - 1]:
                if (mask & selected).bit_count() == cap:
                    candidates &= ~mask
            if walk(candidates, selected, needed - 1):
                return True
        return False

    feasible = walk(initial, 0, budget)
    return feasible, nodes


def certified_table():
    spaces = all_spaces()
    group = symmetry_group()
    targets = sorted(read_targets(), key=lambda entry: -entry[0].bit_count())
    proven = {}
    routes = Counter()
    search_nodes = 0
    for space, target in targets:
        orbit = {pack(g[u] for u in elements(space)) for g in group}
        if not orbit <= spaces or not orbit.isdisjoint(proven):
            raise ValueError("duplicated or inadmissible orbit")
        if output_dimension(space) >= target:
            routes["flattening"] += 1
        else:
            feasible, nodes = cover_possible(space, proven, target - 1)
            if feasible:
                raise ValueError(f"one-sided test did not prove {target} for space {space}")
            routes["restrictions"] += 1
            search_nodes += nodes
        proven.update(dict.fromkeys(orbit, target))
    if proven.keys() != spaces or proven[1] != 16:
        raise ValueError("incomplete six-term table or unexpected unrestricted result")
    # A one-dimensional input gives an injective six-dimensional map.
    # Confirm that the profile search cannot certify the false bound 7.
    line_constraint = span(1 << i for i in range(5))
    larger = {e: b for e, b in proven.items() if e != line_constraint}
    possible, _ = cover_possible(line_constraint, larger, 6)
    if output_dimension(line_constraint) != 6 or not possible:
        raise ValueError("failed positive control at a feasible budget")
    print(f"{len(targets)} orbits, {len(proven)} actual spaces, unrestricted lower bound {proven[1]}")
    print(f"{dict(routes)}, {search_nodes} profile search nodes")
    return proven


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="tab-separated dual-space mask and certified lower bound")
    args = parser.parse_args()
    verified = certified_table()
    if args.output:
        args.output.write_text("".join(f"{space}\t{value}\n" for space, value in sorted(verified.items())))


if __name__ == "__main__":
    main()
