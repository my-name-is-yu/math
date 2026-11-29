"""Exact F2 Dicke minimum and MM2 Koszul slice probe.

It checks the listed F2 subset sums and the determinant of the specified matrix. The reductions from tensor rank are in the notes.
"""
from itertools import combinations, product

from sympy import Matrix, eye, kronecker_product, zeros


def xor_masks(items):
    total = 0
    for item in items:
        total ^= item
    return total


def binary_dicke():
    bits = tuple(product(range(2), repeat=4))
    local = ((1, 0), (0, 1), (1, 1))
    factors = tuple(product(local, repeat=4))
    atoms = tuple(sum(1 << i for i, p in enumerate(bits)
                      if all(f[j][p[j]] for j in range(4))) for f in factors)
    assert len(atoms) == len(set(atoms)) == 81
    target = sum(1 << i for i, p in enumerate(bits) if sum(p) == 2)
    for terms in range(1, 6):
        middle = terms // 2
        left = {}
        for indices in combinations(range(len(atoms)), middle):
            left.setdefault(xor_masks(atoms[i] for i in indices), []).append(indices)
        solution = None
        for right_indices in combinations(range(len(atoms)), terms-middle):
            needed = target ^ xor_masks(atoms[j] for j in right_indices)
            solution = next((I + right_indices for I in left.get(needed, ())
                             if not set(I).intersection(right_indices)), None)
            if solution is not None:
                break
        print(f'F2 D(4,2), length {terms}: {solution}')
        if solution is not None:
            assert xor_masks(atoms[i] for i in solution) == target
            print('Factors:', tuple(factors[i] for i in solution))
            assert terms == 5
            return
    raise AssertionError('no F2 length-5 witness')


def mm_koszul():
    pair = tuple(product(range(2), repeat=2))
    slices = []
    for coeff in (eye(2), Matrix([[0, 1], [0, 0]]), Matrix([[0, 0], [1, 0]])):
        X = zeros(4)
        for i, j, k in product(range(2), repeat=3):
            X[pair.index((k, i)), pair.index((j, k))] += coeff[i, j]
        slices.append(X)
    X, Y, Z = slices
    K = Matrix.vstack(
        Matrix.hstack(-Y, X, zeros(4)),
        Matrix.hstack(-Z, zeros(4), X),
        Matrix.hstack(zeros(4), -Z, Y),
    )
    assert X.det() in (-1, 1)
    commutator = (X.inv()*Y)*(X.inv()*Z) - (X.inv()*Z)*(X.inv()*Y)
    assert commutator.det() == 1
    assert K.det() in (-1, 1)
    pure_example = kronecker_product(Matrix([[0,1,0],[0,0,1],[0,0,0]]),
                                      Matrix([[0,1],[0,0]]))
    assert pure_example.rank() == 2
    print(f'MM2 projected Koszul: det(commutator)=1, det(K)={K.det()}, rank(K)=12, pure wedge cap=2')


if __name__ == '__main__':
    binary_dicke()
    mm_koszul()
