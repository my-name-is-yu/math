"""Audit the rectangular and seven-term quotient exclusions by original coset sizes.

This independent replay uses Python integers and no SAT or C++ search code.
It checks the listed restricted domains and budgets, plus direct positive
and negative controls. Profile coverage is checked by the other verifiers.
"""

from functools import cache
from itertools import combinations
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def reduce_vector(x, rows):
    for pivot, row in rows:
        if x & pivot:
            x ^= row
    return x


def echelon(values):
    rows = {}
    for x in values:
        while x:
            pivot = x & -x
            if pivot not in rows:
                rows[pivot] = x
                break
            x ^= rows[pivot]
    return sorted(rows.items())


@cache
def products(left, right):
    return tuple(sum(v << (right*i) for i in range(left) if (u >> i) & 1)
                 for u in range(1, 1 << left) for v in range(1, 1 << right))


def feasible(left, right, goals, budget):
    h = echelon(goals)
    extra = budget - len(h)
    if extra < 0:
        return False
    if budget >= left*right:
        return True
    require(extra <= 3, "certificate requires more than three quotient generators")
    groups = {}
    for p in products(left, right):
        groups.setdefault(reduce_vector(p, h), []).append(p)
    zero = echelon(groups.get(0, ()))
    weights = {q: len(echelon(reduce_vector(p, zero) for p in rows))
               for q, rows in groups.items() if q}
    order = sorted(weights, key=lambda q: (-weights[q], q))
    index = {q: i for i, q in enumerate(order)}

    def visit(start, flat, capacity):
        if len(flat) == 1 << extra:
            if capacity < budget:
                return False
            contained = echelon(p for q in flat for p in groups.get(q, ()))
            return all(reduce_vector(x, contained) == 0 for x in goals)
        absent = (1 << extra) - len(flat)
        for i in range(start, len(order)):
            q = order[i]
            # Choose the first remaining occupied coset of the final flat.
            # Each still missing coset has weight at most that of q.
            if capacity + absent*weights[q] < budget:
                break
            half = tuple(x ^ q for x in flat)
            if 0 in half or any(index.get(x, i) < i for x in half):
                continue
            if visit(i+1, flat+half, capacity+sum(weights.get(x, 0) for x in half)):
                return True
        return False

    return visit(0, (0,), len(zero))


def slices(domain):
    result = [0] * 13
    for j, poly in enumerate(domain):
        for i in range(poly.bit_length()):
            if poly & (1 << i):
                for b in range(7):
                    result[i+b] |= 1 << (7*j+b)
    return result


def controls():
    pool = products(2, 2)
    for budget in (2, 3, 4):
        bases = [echelon(choice) for choice in combinations(pool, budget)]
        for marked in pool:
            goals = (1, 6, 8, marked)
            direct = any(all(reduce_vector(x, basis) == 0 for x in goals) for basis in bases)
            require(feasible(2, 2, goals, budget) == direct, "two-term control disagrees")


def main():
    controls()
    for filename, expected in (("rect67-quotients.txt", 67), ("rank7-sum-restrictions.txt", 1172)):
        count = 0
        for line in (Path("proofs") / filename).read_text().splitlines():
            if line.startswith(("#", "profiles ")):
                continue
            fields, values = line.split("|")
            budget = int(fields.split()[-1]) - 1
            domain = tuple(int(x, 16) for x in values.split())
            require(3 <= len(domain) <= 4 and len(echelon(domain)) == len(domain)
                    and all(0 < x < (64 if filename.startswith("rect") else 128) for x in domain),
                    "malformed input domain")
            require(not feasible(len(domain), 7, slices(domain), budget),
                    f"{filename}: feasible restricted span on {domain}")
            count += 1
        require(count == expected, "incomplete audit")
        print(f"{filename}: {count} exclusions independently replayed", flush=True)


if __name__ == "__main__":
    main()
