"""Verify the simultaneous input/output actions directly on binary polynomials."""
from itertools import product


def multiply(a, b):
    total = 0
    while b:
        if b & 1:
            total ^= a
        a <<= 1
        b >>= 1
    return total


def generators(width):
    # Store the image of each polynomial mask. Bit i is the x^i coefficient.
    powers = [1]
    for _ in range(1, width):
        powers.append(multiply(powers[-1], 3))  # (x+1)^i
    reversal, translation = [], []
    for p in range(1 << width):
        reverse = shift = 0
        for i, power in enumerate(powers):
            if p & (1 << i):
                shift ^= power
                reverse |= 1 << (width - 1 - i)
        reversal.append(reverse)
        translation.append(shift)
    return reversal, translation


def compose(left, right):
    return tuple(left[index] for index in right)


def check(shape):
    n, m = shape
    widths = (n, m, n + m - 1)
    by_width = [generators(width) for width in widths]
    generators_together = list(zip(*by_width))
    identity = tuple(tuple(range(1 << width)) for width in widths)
    group = {identity}
    queue = [identity]
    while queue:
        point = queue.pop()
        for generator in generators_together:
            target = tuple(compose(g, p) for g, p in zip(generator, point))
            if target not in group:
                group.add(target)
                queue.append(target)
    if len(group) != 6:
        raise ValueError(f"unexpected action order for {shape}")
    for a, b in product(range(1 << n), range(1 << m)):
        ab = multiply(a, b)
        if multiply(b, a) != ab:
            raise ValueError("exchange failed")
        for left, right, output in group:
            if multiply(left[a], right[b]) != output[ab]:
                raise ValueError("inconsistent action on the product")
    anchor_actions = set()
    for permutation in group:
        both_sides = []
        # A dual form carried along with its input has unchanged evaluation.
        for width, mapping in zip(widths[:2], permutation[:2]):
            inverse = [0] * len(mapping)
            for a, ga in enumerate(mapping):
                inverse[ga] = a
            dual = [sum((((f & inverse[1 << j]).bit_count() % 2) << j)
                        for j in range(width)) for f in range(len(mapping))]
            anchors = (1, 1 << (width - 1), (1 << width) - 1)
            if {dual[f] for f in anchors} != set(anchors):
                raise ValueError("anchors not permuted")
            both_sides.append(tuple(anchors.index(dual[f]) for f in anchors))
            for a, f in product(range(len(mapping)), repeat=2):
                if ((dual[f] & mapping[a]).bit_count() - (f & a).bit_count()) % 2:
                    raise ValueError("dual pairing failed")
        if both_sides[0] != both_sides[1]:
            raise ValueError("left and right evaluation points move differently")
        anchor_actions.add(both_sides[0])
    if len(anchor_actions) != 6:
        raise ValueError("incomplete action on evaluation points")
    classes = {frozenset(left[a] for left, _, _ in group) for a in range(1, 1 << n)}
    if sum(map(len, classes)) != (1 << n) - 1:
        raise ValueError("input orbits fail to partition the nonzero inputs")
    return len(group), len(classes)


if __name__ == "__main__":
    for shape in ((5, 5), (6, 6), (6, 7), (7, 7)):
        order, orbits = check(shape)
        print(f"{shape[0]}x{shape[1]}: all input pairs, {order} actions, {orbits} nonzero left-word orbits")
