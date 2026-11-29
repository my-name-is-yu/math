#!/usr/bin/env python3
"""Check affine pullbacks and count excluded populated defect classes."""

from collections import Counter
from itertools import combinations, product

from verify_morse import matrix_rank, mobius, xor


def convolution(a, b):
    return xor(b << i for i in range(a.bit_length()) if a >> i & 1)


class QuadraticSpace:
    def __init__(self, n):
        self.n = n
        self.pairs = tuple(combinations(range(2 * n), 2))
        self.targets = [0] * (2 * n - 1)
        for k, (i, j) in enumerate(self.pairs):
            if i < n <= j:
                self.targets[i + j - n] |= 1 << k
        self.target_pivots = [(row & -row, row) for row in self.targets]

    def quadratic_product(self, u, v):
        return sum((((u >> i & v >> j) ^ (u >> j & v >> i)) & 1) << k
                   for k, (i, j) in enumerate(self.pairs))

    def element(self, terms):
        return sum(1 << self.pairs.index(tuple(sorted(pair))) for pair in terms)

    def rational_quotient(self, form):
        # First remove the all-sums evaluation using an interior mixed term.
        if form & (self.targets[1] & -self.targets[1]):
            form ^= xor(self.targets)
        for target in (self.targets[0], self.targets[-1]):
            if form & target:
                form ^= target
        return form

    def quotient(self, form):
        for pivot, row in self.target_pivots:
            if form & pivot:
                form ^= row
        return form


def combine_images(form, images):
    return xor(image for i, image in enumerate(images) if form >> i & 1)


def matrix_linears(n, matrix):
    """Return the 2n linear forms taking (P,Q) to (A,B)."""
    a, b, c, d = matrix
    return tuple(
        sum(((factor << j) >> i & 1) << (j + offset)
            for factor, offset in ((left, 0), (right, n - 1))
            for j in range(n - 1))
        for left, right in ((a, b), (c, d))
        for i in range(n)
    )


def span(vectors):
    elements = [0]
    for vector in vectors:
        assert vector not in elements
        elements += [v ^ vector for v in elements]
    return elements


def local_linears(n):
    # Coefficients of value/first jet at 0, 1, infinity, then residue mod t²+t+1.
    masks = ((1, 2), ((1 << n) - 1, sum(1 << i for i in range(1, n, 2))),
             (1 << (n - 1), 1 << (n - 2)))
    if n == 5:
        masks += ((0b01101, 0b10110),)
    return [(u, v, u << n, v << n) for u, v in masks]


def check_pullback(n, matrix):
    a, b, c, d = matrix
    original, smaller = QuadraticSpace(n), QuadraticSpace(n - 1)
    linears = matrix_linears(n, matrix)
    images = tuple(smaller.quadratic_product(linears[i], linears[j])
                   for i, j in original.pairs)
    coefficient_factor = convolution(a, d) ^ convolution(b, c)
    assert coefficient_factor
    for i, target in enumerate(original.targets):
        expected = xor(row for j, row in enumerate(smaller.targets)
                       if i >= j and coefficient_factor >> (i - j) & 1)
        assert combine_images(target, images) == expected
    # Direct evaluation is independent of the coordinate pullback calculation.
    for p, q in product(range(1 << smaller.n), repeat=2):
        assignment = p | q << smaller.n
        evaluated = sum(((row & assignment).bit_count() & 1) << i
                        for i, row in enumerate(linears))
        left = convolution(a, p) ^ convolution(b, q)
        right = convolution(c, p) ^ convolution(d, q)
        assert evaluated == left | right << n
        affine = convolution(convolution(a, c), convolution(p, p))
        affine ^= convolution(convolution(b, d), convolution(q, q))
        assert convolution(left, right) ^ affine == convolution(coefficient_factor, convolution(p, q))
    return tuple(smaller.quotient(image) for image in images)


def affine_shifts(linears, smaller_inputs):
    columns = [sum((row >> j & 1) << i for i, row in enumerate(linears))
               for j in range(smaller_inputs)]
    assert matrix_rank(columns) == smaller_inputs
    complement = []
    for i in range(len(linears)):
        if matrix_rank([*columns, *complement, 1 << i]) > smaller_inputs + len(complement):
            complement.append(1 << i)
    return span(complement)


def truth_table_crosscheck(space, matrices, classes):
    """Cross-check the matrix census directly in the Boolean function space."""
    smaller = QuadraticSpace(space.n - 1)
    width = 1 << (2 * smaller.n)
    variables = [sum((assignment >> i & 1) << assignment for assignment in range(width))
                 for i in range(2 * smaller.n)]
    aff_and_target = [(1 << width) - 1, *variables]
    aff_and_target.extend(
        xor(variables[i] & variables[j] for k, (i, j) in enumerate(smaller.pairs)
            if target >> k & 1)
        for target in smaller.targets
    )
    baseline_rank = matrix_rank(aff_and_target)
    assert baseline_rank == 1 + len(variables) + len(smaller.targets)
    u, _, upper_u, _ = local_linears(space.n)[-1]
    for matrix, images in matrices.items():
        linears = matrix_linears(space.n, matrix)
        substituted_vars = [combine_images(row, variables) for row in linears]
        monomial_tables = [substituted_vars[i] & substituted_vars[j] for i, j in space.pairs]
        for q in classes:
            q_table = combine_images(q, monomial_tables)
            disappears = matrix_rank([*aff_and_target, q_table]) == baseline_rank
            assert disappears == (combine_images(q, images) == 0), (matrix, q)
        shifts = affine_shifts(linears, len(variables))
        assert len(shifts) == 4
        for shift in shifts:
            shifted = [table ^ (aff_and_target[0] if shift >> i & 1 else 0)
                       for i, table in enumerate(substituted_vars)]
            first_gate = combine_images(u, shifted) & combine_images(upper_u, shifted)
            second_gate = first_gate & shifted[1]  # a1 * (u*U)
            assert matrix_rank([*aff_and_target, first_gate, second_gate]) == baseline_rank + 2


def fiber_data(space, forms):
    counts, first, effective = Counter(), {}, set()
    for form in forms:
        q = space.quotient(form)
        r = space.rational_quotient(form)
        counts[q] += 1
        if q and first.setdefault(q, r) != r:
            effective.add(q)
    return counts, effective


def all_decomposables(space):
    # Choose the two least nonzero points of each two-plane.
    for u in range(1, 1 << (2 * space.n)):
        for v in range(u + 1, 1 << (2 * space.n)):
            if v < u ^ v:
                yield space.quadratic_product(u, v)


def verify_rational_slices(n, full_census):
    space = QuadraticSpace(n)
    place_factors = (2, 3, 1)  # t, t+1, and degree cap for infinity
    restrictions = [check_pullback(n, (a, 0, 0, b)) for a, b in product(place_factors, repeat=2)]
    local_classes = []
    for place, basis in enumerate(local_linears(n)):
        coordinate_forms = [space.quadratic_product(u, v) for u, v in combinations(basis, 2)]
        diagonal = restrictions[4 * place] if place < 3 else None
        forms = {space.quadratic_product(u, v) for u, v in combinations(span(basis)[1:], 2)}
        _, effective = fiber_data(space, forms)
        local_classes.append(effective)
        if diagonal is not None:
            assert all(combine_images(form, diagonal) == 0 for form in coordinate_forms)
    assert [len(classes) for classes in local_classes] == ([11, 11, 11, 10] if n == 5 else [11] * 3)
    assert sum(map(len, local_classes)) == len(set.union(*local_classes))
    print(f"Mul{n}: checked all nine rational slices on all {1 << (2 * (n-1))} inputs each")
    print(f"Mul{n}: effective local classes by place: {list(map(len, local_classes))}")
    for i, classes in enumerate(local_classes):
        excluded = sum(any(combine_images(q, image) == 0 for image in restrictions) for q in classes)
        print(f"  place {i}: {excluded}/{len(classes)} killed by a rational slice")
    if full_census:
        counts, effective = fiber_data(space, all_decomposables(space))
        variables = 1 << (2 * n)
        assert sum(counts.values()) == (variables - 1) * (variables - 2) // 6
        populated = set(counts) - {0}
        killed = {q for q in populated if any(combine_images(q, images) == 0 for images in restrictions)}
        print(f"  {sum(counts.values())} decomposable forms, {len(populated)} populated nonzero classes")
        diagonal = restrictions[0::4]
        killed_diagonal = {q for q in killed if any(combine_images(q, image) == 0 for image in diagonal)}
        print(f"  {len(killed)} populated classes killed, including {len(killed & effective)}/{len(effective)} effective")
        print(f"  {len(killed_diagonal)} killed by diagonal slices")
        if n == 5:
            assert effective == set.union(*local_classes)
    if n == 5:
        matrices = [matrix for matrix in product(range(4), repeat=4)
                    if convolution(matrix[0], matrix[3]) != convolution(matrix[1], matrix[2])]
        images = {matrix: check_pullback(n, matrix) for matrix in matrices}
        all_effective = set.union(*local_classes)
        survivors = {q for q in all_effective if all(combine_images(q, rows) for rows in images.values())}
        u, v, upper_u, upper_v = local_linears(n)[3]
        assert survivors == {space.quotient(space.quadratic_product(u, upper_u))}
        assert len(images) == 192 and len(all_effective - survivors) == 42
        truth_table_crosscheck(space, images, all_effective)
        print("  all 192 polynomial matrices: 42/43 effective classes killed; only P* survives")
        print("  P* prefix u*U, a1*(u*U): both defects survive all 768 affine slices")

        # A reachable (quadratic defect, high rank) = (1,1) prefix.
        anchor = space.quadratic_product(u, upper_v)
        assert space.quotient(anchor) in local_classes[3]
        witness = (1, 2, 3, 1)
        assert combine_images(anchor, images[witness]) == 0
        assert all(combine_images(anchor, rows) for rows in restrictions)
        left_high = upper_u ^ u ^ v
        gate = [((assignment & u).bit_count() & 1) &
                ((assignment & upper_v).bit_count() & 1) for assignment in range(1024)]
        cubic = mobius(value & ((assignment & left_high).bit_count() & 1)
                       for assignment, value in enumerate(gate))
        assert max(mask.bit_count() for mask in cubic) == 3
        linears = matrix_linears(n, witness)
        first = combine_images(u, linears)
        second = combine_images(upper_v, linears)
        assert first == second and first
        assert combine_images(left_high, linears) == 0
        print("  reachable (1,1) prefix u*V, (U+u+v)*(u*V): two defect directions lost")

        g_plus_h = space.element(((0, 2), (2, 5), (0, 7)))
        assert space.quotient(g_plus_h) != 0 and combine_images(g_plus_h, restrictions[0]) == 0
        print("  PROOF_REPAIR return: nonzero defect class killed by the (0,0) slice")


if __name__ == "__main__":
    verify_rational_slices(4, True)
    verify_rational_slices(5, True)
