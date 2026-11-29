"""Verify full six-input coefficient circuits and every admissible shift subset."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


def insert(basis, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = vector
            return
        vector ^= basis[pivot]


def canonical(basis):
    # Echelonize below each pivot to make a unique key for the subspace.
    rows = dict(basis)
    for i in sorted(rows):
        for j in rows:
            if j > i and (rows[j] >> i) & 1:
                rows[j] ^= rows[i]
    return tuple(rows[j] for j in sorted(rows, reverse=True))


def remainder(vector, canonical_rows):
    for row in canonical_rows:
        if (vector >> (row.bit_length() - 1)) & 1:
            vector ^= row
    return vector


def level_one_lower(canonical_target, products, affine_basis):
    # All computations here use full 64-bit truth vectors modulo affine.
    # A one-dimensional extension that works must contain a product
    # outside the target, so its nonzero coset occurs in this partition.
    fibers = {}
    for product in products:
        coset = remainder(product, canonical_target)
        fibers.setdefault(coset, []).append(product)
    inside = affine_basis.copy()
    for product in fibers.pop(0, []):
        insert(inside, product)
    t = len(canonical_target)
    d = t - len(affine_basis)
    if len(inside) == t:
        return d
    for fiber in fibers.values():
        extension = inside.copy()
        for product in fiber:
            insert(extension, product)
        if len(extension) == t + 1:
            return d + 1
    return d + 2


def linear(mask, point):
    return (mask & point).bit_count() % 2


def truth_table(fn):
    return sum(fn(x) << x for x in range(64))


def pairs(field):
    return [tuple(map(int, entry.split(":"))) for entry in field.split()]


def xor_mask(wires, mask):
    check(0 <= mask < 1 << len(wires), "wire index out of range")
    value = 0
    for j, wire in enumerate(wires):
        if (mask >> j) & 1:
            value ^= wire
    return value


def verify_shared_circuit(affine, targets):
    lines = Path(__file__).with_name("unrestricted.txt").read_text().splitlines()
    rows = [list(map(int, line.split())) for line in lines if not line.startswith("#")]
    check(len(rows) == 20 and len(rows[-1]) == len(targets), "shared circuit size")
    wires = affine.copy()
    for i, (left, right) in enumerate(rows[:-1]):
        if i >= 4:
            # The shifted gates are parallel and can be kept independently.
            check(left < 1<<10 and right < 1<<10, "shift depends on a higher gate")
        wires.append(xor_mask(wires, left) & xor_mask(wires, right))
    for i, (mask, target) in enumerate(zip(rows[-1], targets)):
        check(xor_mask(wires, mask) == target, f"shared construction output {i}")
        if i >= 3:
            check(mask == (1<<10) | (1<<(i+8)), "return dependency")
        else:
            check(mask < (1<<10), "prefix depends on a higher gate")


def main(path):
    all_bits = (1 << 64) - 1
    lines = [truth_table(lambda x: linear(mask, x)) for mask in range(64)]
    a, b, c, d, e, f = (lines[1 << i] for i in range(6))
    u = a & (b ^ d)
    v = (a ^ c) & d
    w = ((a ^ b ^ c) & (a ^ d)) ^ a
    p = u ^ w ^ e
    q = u ^ v ^ f
    targets = [u, v, w]
    affine = [all_bits, a, b, c, d, e, f]

    # Independent degree test: membership in the truth-table evaluation
    # space of 1, x_i, x_i x_j. No ANF derivative from the search is used.
    quad_basis = {}
    for tt in affine + [u1 & u2 for u1, u2 in combinations(affine[1:], 2)]:
        insert(quad_basis, tt)
    check(len(quad_basis) == 22, "quadratic space dimension")
    shifts = []
    for left in range(64):
        for right in range(64):
            value = (p & q) ^ ((p ^ lines[left]) & (q ^ lines[right]))
            enlarged = quad_basis.copy()
            insert(enlarged, value)
            if len(enlarged) == 22 and (left, right) != (0, 0):
                shifts.append((left, right))
                targets.append(value)
    check(len(shifts) == 15, "unexpected number of admissible shifts")

    verify_shared_circuit(affine, targets)

    best = [100] * (1 << len(shifts))
    costs = Counter()
    for line_number, row in enumerate(path.read_text().splitlines(), start=1):
        if row.startswith("#"):
            continue
        cost_field, gates_field, outputs_field = row.split("|")
        gates = pairs(gates_field)
        cost = int(cost_field)
        check(cost == len(gates), f"gate count at row {line_number}")
        wires = affine.copy()
        for left, right in gates:
            check(0 < left < 64 and 0 < right < 64, "invalid factor mask")
            wires.append(lines[left] & lines[right])
        covered = set()
        for i, mask in pairs(outputs_field):
            check(0 <= i < len(targets) and i not in covered, "invalid output index")
            check(xor_mask(wires, mask) == targets[i], f"truth-table mismatch at row {line_number}, output {i}")
            covered.add(i)
        check({0, 1, 2} <= covered, f"missing prefix output at row {line_number}")
        coverage = sum(1 << (i - 3) for i in covered if i >= 3)
        best[coverage] = min(best[coverage], cost)
        costs[cost] += 1
    # Propagate the best circuit from supersets to subsets.
    for i in range(len(shifts)):
        for mask in range(len(best)):
            if not ((mask >> i) & 1):
                best[mask] = min(best[mask], best[mask | (1 << i)])
    base = {}
    for tt in affine + targets[:3]:
        insert(base, tt)
    check(len(base) == 10, "affine and prefix rank")
    affine_basis = {}
    for tt in affine:
        insert(affine_basis, tt)
    # Distinct products modulo affine; choosing a representative per class
    # preserves memberships and ranks after adjoining all affine functions.
    affine_key = canonical(affine_basis)
    distinct = {}
    for left, right in combinations(lines[1:], 2):
        tt = left & right
        distinct[remainder(tt, affine_key)] = tt
    check(len(distinct) == 651, "nonzero decomposable classes")
    dims = Counter()
    gap_counts = Counter()
    costs_by_pair = Counter()
    cache = {}
    # Build each subset's canonical target from its parent only once.
    spaces = {0:canonical(base)}
    space_extensions = {}
    for mask, cost in enumerate(best):
        if mask:
            i = (mask & -mask).bit_length() - 1
            parent_key = spaces[mask ^ (1 << i)]
            edge = (parent_key, i)
            if edge not in space_extensions:
                basis = {v.bit_length()-1:v for v in parent_key}
                insert(basis, targets[3+i])
                space_extensions[edge] = canonical(basis)
            spaces[mask] = space_extensions[edge]
        key = spaces[mask]
        d = len(key) - len(affine_basis)
        r = d - 3
        if key not in cache:
            cache[key] = level_one_lower(key, distinct.values(), affine_basis)
        q_min = cache[key]
        check(cost == q_min, f"coefficient cost {cost} and lower bound {q_min} for {mask}")
        unrestricted = min(q_min, d+1)  # See the saturation argument in README.
        dims[r] += 1
        gap_counts[r,q_min-unrestricted] += 1
        costs_by_pair[unrestricted,q_min] += 1
    print("distinct targets modulo affine:", len(cache))
    print("exact (unrestricted, level-one) costs:", dict(sorted(costs_by_pair.items())))
    print("counts with gap=1 by return dimension:", [gap_counts[r,1] for r in range(8)])
    print("nonzero shifts:", shifts)
    print("coefficient circuits by AND count:", dict(sorted(costs.items())))
    print("all subset counts by dimension modulo prefix:", dict(sorted(dims.items())))
    print(f"verified {sum(costs.values())} circuits on all 64 inputs and {len(best)} shift subsets")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("coefficients.txt"))
