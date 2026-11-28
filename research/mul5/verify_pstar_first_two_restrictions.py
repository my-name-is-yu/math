#!/usr/bin/env python3
"""Count immediate quadratic-first P* states surviving the Mul4 restrictions."""

from itertools import product

from verify_morse import matrix_rank
from verify_pstar_histories import pivots, reduce_by, variable_tables
from verify_restrictions import QuadraticSpace, combine_images, convolution, local_linears, matrix_linears, span


def subset_sums(rows):
    sums = [0]
    for row in rows:
        sums += [old ^ row for old in sums]
    return sums


def complement(rows, n):
    basis = list(rows)
    for i in range(n):
        unit = 1 << i
        if matrix_rank([*basis, unit]) == len(basis) + 1:
            basis.append(unit)
    assert len(basis) == n
    return basis[len(rows):]


def restrictions(left, right):
    """Only slices where the image of the high cubic part is zero matter."""
    small = QuadraticSpace(4)
    forbidden_m = [[] for _ in range(1024)]
    for matrix in product(range(4), repeat=4):
        a, b, c, d = matrix
        if convolution(a, d) == convolution(b, c):
            continue
        linears = matrix_linears(5, matrix)
        image = subset_sums(linears)
        left_image, right_image = image[left], image[right]
        defect = small.quadratic_product(left_image, right_image)
        assert small.quotient(defect) != 0
        quotient = pivots([*small.targets, defect])
        low = (0, left_image, right_image, left_image ^ right_image)
        cuts = {
            ell: bytearray(reduce_by(small.quadratic_product(ell, m), quotient) == 0 for m in range(256))
            for ell in low
        }
        for ell in range(1024):
            ell_image = image[ell]
            if ell_image in cuts:
                forbidden_m[ell].append((cuts[ell_image], image))
    return forbidden_m


def allowed(ell, m, constraints):
    return all(not cut[image[m]] for cut, image in constraints[ell])


def direct_check(left, right, ell, m, proposed):
    small = QuadraticSpace(4)
    inputs = variable_tables(8)
    target_monomials = [inputs[i] & inputs[j] for i, j in small.pairs]
    target = [combine_images(row, target_monomials) for row in small.targets]
    base = [(1 << 256) - 1, *inputs, *target]
    from verify_restrictions import affine_shifts
    for matrix in product(range(4), repeat=4):
        a, b, c, d = matrix
        if convolution(a, d) == convolution(b, c):
            continue
        linears = matrix_linears(5, matrix)
        pulled = [combine_images(row, inputs) for row in linears]
        for shift in affine_shifts(linears, 8):
            X = [row ^ (base[0] if shift >> i & 1 else 0) for i, row in enumerate(pulled)]
            q = combine_images(left, X) & combine_images(right, X)
            g = combine_images(ell, X) & (q ^ combine_images(m, X))
            if matrix_rank([*base, q, g]) != 18:
                assert not proposed
                return
    assert proposed


def count(left, right):
    constraints = restrictions(left, right)
    n = 10
    plane = span((left, right))
    count_states, passing = 0, 0
    for colour in span(complement([left, right], n))[1:]:
        outer = span(complement([left, right, colour], n))
        for extra in outer:
            # For the zero outer word, all four choices of the left lift
            # give the same four image vectors. Otherwise the cross block
            # records the left lift, so no results are identified.
            lifts = (colour,) if extra == 0 else (colour ^ shift for shift in plane)
            for ell in lifts:
                for inner in plane:
                    passing += allowed(ell, extra ^ inner, constraints)
                    count_states += 1
    assert count_states == 519180
    for ell, m in ((1, 0), (2, 0), (2 ^ 64, 128), (1023, 191), (141, 305)):
        direct_check(left, right, ell, m, allowed(ell, m, constraints))
    return passing


def main():
    u, v, U, V = local_linears(5)[-1]
    hist = [count(a, b) for a, b in ((u, U), (v, V), (u ^ v, U ^ V))]
    assert len(set(hist)) == 1
    print("Immediate quadratic-first P* states surviving all 768 affine slices by first plane:", hist)
    print(f"Surviving states: {sum(hist):,}/1,557,540")


if __name__ == "__main__":
    main()
