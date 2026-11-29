"""Compare every formal W-product entry with an elementary-basis expansion."""

from math import prod
from pathlib import Path
from subprocess import check_output

from sympy import Matrix


def tensor_product(left, right):
    return [x * y for x in left for y in right]


def add(*terms):
    return list(map(sum, zip(*terms, strict=True)))


def triple(x, y, z):
    return tensor_product(tensor_product(x, y), z)


def form_invariants(degree, weight):
    """Compute c, certify r=3 with a cubic Fourier sum and exclude r<3."""
    entry = [int(j == weight) for j in range(degree + 1)]
    for k in range(degree + 1):
        matrix = Matrix(degree - k + 1, k + 1, lambda a, b: entry[a + b])
        kernel = matrix.nullspace()
        if kernel:
            break
    else:
        raise ValueError("expected an apolar relation")
    # Any s distinct projective powers give a square-free apolar relation
    # of homogeneous degree s: multiply their s vanishing linear forms.
    # For the cubic W, the degree-two kernel consists of multiples of Y^2.
    if k < 3 and (k != 2 or kernel != [Matrix([0, 0, 1])]):
        raise ValueError("the binary quadratic kernel did not exclude two powers")
    # z = 1, omega, omega^2 with weights z^{-weight}/3.
    # The summed coefficient is one exactly when j = weight modulo three.
    if entry != [int((j - weight) % 3 == 0) for j in range(degree + 1)]:
        raise ValueError("three-node weights fail the coefficient check")
    return k, 3


def formula(factors):
    return prod(c for c, _ in factors) + sum(
        (r - c) * prod(other for j, (other, _) in enumerate(factors) if j != i)
        for i, (c, r) in enumerate(factors)
    )


def main():
    cubic, quartic = form_invariants(3, 1), form_invariants(4, 2)
    ranks = tuple(map(formula, [[cubic], [cubic, cubic], [quartic]]))
    if (cubic, quartic, ranks) != ((2, 3), (3, 3), (3, 8, 3)):
        raise ValueError(f"unexpected apolar check: {cubic}, {quartic}, {ranks}")
    print(f"(c,r): W {cubic}, D(4,2) {quartic}; formula {ranks}")

    here = Path(__file__).resolve().parent
    lean = check_output(
        ["lake", "env", "lean", "--run", str(here / "CheckStatementComponents.lean")],
        cwd=here.parent.parent,
        text=True,
    )
    actual = {}
    for line in lean.splitlines():
        name, values = line.split(" ", maxsplit=1)
        actual[name] = [int(value) for value in values.split(",")]

    e, f = [1, 0], [0, 1]
    w = add(triple(f, e, e), triple(e, f, e), triple(e, e, f))
    identity = add(tensor_product(e, e), tensor_product(f, f))
    square = tensor_product(w, w)
    expected = {
        "W": w, "WW": square, "I2WW": tensor_product(identity, square),
        "WWW": tensor_product(square, w),
    }
    if actual.keys() != expected.keys():
        raise ValueError(f"unexpected tensor names: {list(actual)}")
    for name, coefficients in expected.items():
        if actual[name] != coefficients:
            for index, (got, want) in enumerate(zip(actual[name], coefficients, strict=True)):
                if got != want:
                    raise ValueError(f"{name}[{index}] gave {got}, expected {want}")
            raise ValueError(f"{name} has the wrong array length")
        support = [i for i, value in enumerate(coefficients) if value]
        print(f"{name}: {len(coefficients)} coefficients matched; support {support}")


if __name__ == "__main__":
    main()
