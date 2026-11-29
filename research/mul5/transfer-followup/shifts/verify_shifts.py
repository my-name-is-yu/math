"""Check the finite ingredients of the affine-shift bound from truth tables."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

def require(condition):
    if not condition:
        raise ValueError("failed shift certificate check")

def parity(x):
    return x.bit_count() & 1

def linear(mask, n):
    return sum(parity(mask & x) << x for x in range(1 << n))

def quadratic(word, n):
    table = 0
    for bit, (a, b) in enumerate(combinations(range(n), 2)):
        if word >> bit & 1:
            table ^= linear(1 << a, n) & linear(1 << b, n)
    return table

def anf(table, n):
    coefficients = [(table >> x) & 1 for x in range(1 << n)]
    for i in range(n):
        for x in range(1 << n):
            if x >> i & 1:
                coefficients[x] ^= coefficients[x ^ (1 << i)]
    return sum(c << x for x, c in enumerate(coefficients))

def high_shadow(table, n):
    high = sum(1 << x for x in range(1 << n) if x.bit_count() >= 3)
    return anf(table, n) & high

def radical_mask(table, n):
    points = range(1 << n)
    result = 0
    for v in points:
        value_at_zero = (table ^ (table >> v)) & 1
        if all(((table >> x) ^ (table >> (x ^ v))) & 1 == value_at_zero for x in points):
            result |= 1 << v
    return result

def dimension(size):
    require(size > 0 and size & (size - 1) == 0)
    return size.bit_length() - 1

def pencil_census():
    n = 5
    forms = [quadratic(i, n) for i in range(1 << 10)]
    linears = [linear(z, n) for z in range(32)]
    radicals = [radical_mask(form, n) for form in forms]
    # A bucket contains all linear factors giving one common cubic truth-table residue.
    profiles = [Counter(high_shadow(f & a, n) for a in linears) for f in forms]
    census = Counter()
    for p, q in combinations(range(1, len(forms)), 2):
        if q >= p ^ q:
            continue
        d = n - dimension((radicals[p] & radicals[q]).bit_count())
        shifts = sum(multiplicity * profiles[q][high] for high, multiplicity in profiles[p].items())
        census[d, dimension(shifts)] += 1
        if d == 5 and shifts == 4:
            require(any(radicals[i].bit_count() == 8 for i in (p, q, p ^ q)))
    require(sum(census.values()) == 1023 * 1022 // 6)
    require(census == {(3,5):1085, (4,4):16926, (5,1):104160, (5,2):52080})
    print("Five-coordinate pencils by (support, shift dimension):", dict(sorted(census.items())))

def shear_actions():
    n = 4
    tables = [quadratic(f, n) for f in range(64)]
    monomials = [1 << i | 1 << j for i, j in combinations(range(n), 2)]
    actions = []
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            permutation = [x ^ (((x >> a) & 1) << b) for x in range(16)]
            require(len(set(permutation)) == 16)
            action = []
            for table in tables:
                changed = sum(((table >> y) & 1) << x for x, y in enumerate(permutation))
                coeff = anf(changed, n)
                action.append(sum(((coeff >> m) & 1) << bit for bit, m in enumerate(monomials)))
            actions.append(action)
    return actions

def orbit(pencil, actions):
    visited = {pencil}
    queue = [pencil]
    for p, q in queue:
        for g in actions:
            a, b = g[p], g[q]
            image = tuple(sorted((a, b, a ^ b))[:2])
            if image not in visited:
                queue.append(image)
                visited.add(image)
    return visited

def check_circuit(record):
    n = 6
    p_word, q_word = record["core"]
    require(0 < p_word < q_word < p_word ^ q_word < 64)
    # Lower four input bits are the core coordinates; the final two are E,F.
    p0 = sum(((quadratic(p_word, 4) >> (x & 15)) & 1) << x for x in range(64))
    q0 = sum(((quadratic(q_word, 4) >> (x & 15)) & 1) << x for x in range(64))
    p, q = p0 ^ linear(16, n), q0 ^ linear(32, n)
    wires = [linear(1 << i, n) for i in range(6)] + [p0, q0]
    require(len(record["gates"]) <= 9)
    for left, right in record["gates"]:
        require(0 < left < 64 and 0 < right < 64)
        wires.append(linear(left, n) & linear(right, n))
    allowed = set()
    for l in range(16):
        for m in range(16):
            target = (p & q) ^ ((p ^ linear(l, n)) & (q ^ linear(m, n)))
            if high_shadow(target, n) == 0:
                allowed.add((l, m))
    covered = set()
    for l, m, mask in record["outputs"]:
        require(0 <= mask < (1 << len(wires)) and (l, m) not in covered)
        target = (p & q) ^ ((p ^ linear(l, n)) & (q ^ linear(m, n)))
        value = 0
        for i, t in enumerate(wires):
            if mask >> i & 1:
                value ^= t
        require(value == target)
        covered.add((l, m))
    require(covered == allowed and len(allowed) == 16)
    return (p_word, q_word)

def four_coordinate_circuits():
    records = json.loads(Path(__file__).with_name("shift-circuits.json").read_text())
    radicals = [radical_mask(quadratic(f, 4), 4) for f in range(64)]
    full_support = {(p, q) for p, q in combinations(range(1, 64), 2)
                    if q < p ^ q and radicals[p] & radicals[q] == 1}
    actions = shear_actions()
    covered = set()
    for record in records:
        pencil = check_circuit(record)
        images = orbit(pencil, actions)
        require(not images & covered)
        covered |= images
        print("Core", pencil, "orbit", len(images), "all 16 shifts in", len(record["gates"]), "extra products")
    require(covered == full_support and len(covered) == 546)

if __name__ == "__main__":
    pencil_census()
    four_coordinate_circuits()
