"""Construct Fan–Hasan CRT seeds and write their coefficient certificates."""

import argparse

from verify_extensions import rank_one
from symmetries import shift_polynomial


def polynomial_remainder(value, modulus):
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length() - modulus.bit_length())
    return value


def local_masks(basis_images, truncated=False):
    width = max(basis_images).bit_length()
    forms = [1, 2, 3] if width == 2 else list(range(1, 1 << width))
    if width == 3:
        forms = [1, 2, 4, 3, 5] if truncated else [1, 2, 4, 3, 5, 6]
    return [
        sum(((form & image).bit_count() % 2) << i for i, image in enumerate(basis_images))
        for form in forms
    ]


def crt_images(n):
    moduli = {6: (4, 5, 7, 11), 7: (4, 5, 7, 11, 13), 8: (4, 5, 7, 11, 13)}
    infinity = {6: 2, 7: 1, 8: 3}[n]
    images = [[polynomial_remainder(1 << i, modulus) for i in range(n)]
              for modulus in moduli[n]]
    return images + [[1 << (n-1-i) if n-1-i < infinity else 0 for i in range(n)]]


def jet_evaluations(width,orders,quadratic):
    at0,at1,inf=orders
    masks=[[(1<<j)&((1<<at0)-1) for j in range(width)],
           [shift_polynomial(1<<j,width)&((1<<at1)-1) for j in range(width)]]
    fields=([7] if quadratic else [])+[11,13]
    masks.extend([[polynomial_remainder(1<<j,m) for j in range(width)] for m in fields])
    masks.append([1<<(width-1-j) if width-1-j<inf else 0 for j in range(width)])
    return masks,[1<<at0,1<<at1,*fields,1<<inf]


def crt_masks(n):
    *finite, infinity = crt_images(n)
    return [form for image in finite for form in local_masks(image)] + local_masks(infinity, True)


def bits(value, width):
    return f"{value:0{width}b}"[::-1]


def hankel_rows(n):
    return [sum(1 << (n*i+j) for i in range(n) for j in range(n) if i+j == d)
            for d in range(2*n-1)]


def span_coefficients(matrices, targets):
    """Particular coefficient rows and a basis for the kernel in product coordinates."""
    pivots = {}
    kernel = []
    independent = []

    def reduce(matrix, combination):
        while matrix and matrix.bit_length()-1 in pivots:
            value, coordinate = pivots[matrix.bit_length()-1]
            matrix ^= value
            combination ^= coordinate
        return matrix, combination

    for i, matrix in enumerate(matrices):
        matrix, combination = reduce(matrix, 1 << i)
        if matrix:
            pivots[matrix.bit_length()-1] = matrix, combination
            independent.append(i)
        else:
            kernel.append(combination)
    particular = []
    for target in targets:
        residual, combination = reduce(target, 0)
        if residual:
            raise ValueError("pool does not span all outputs")
        particular.append(combination)
    return particular, kernel, independent



def certificate(n, factors):
    particular, _, independent = span_coefficients(
        [rank_one(a, b, n) for a, b in factors], hankel_rows(n)
    )
    yield f"{n} {len(independent)}"
    for i in independent:
        left, right = factors[i]
        output = sum(((row >> i) & 1) << d for d, row in enumerate(particular))
        yield f"{bits(left, n)} {bits(right, n)} {bits(output, 2*n-1)}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=(6, 7, 8))
    args = parser.parse_args()
    print(*certificate(args.n, [(form, form) for form in crt_masks(args.n)]), sep="\n")


if __name__ == "__main__":
    main()
