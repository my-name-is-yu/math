"""Test anchored left profiles by tight restrictions and bilinear coefficients.

An obstruction excludes the given left profile in a normalized independent
basis of product matrices, allowing independent choices of right forms. Passing the linear tests is a necessary condition for a decomposition.
The program does not enumerate profiles or prove a global lower bound.
"""

import argparse
from collections import Counter
from functools import cache

from verify_rank7 import extend, linear_span, members, multiply, require, restrictions


def generators(values):
    basis = {}
    return [x for x in values if extend(basis, x)]


def annihilator(equations, width):
    rows = {}
    for x in equations:
        extend(rows, x)
    result = []
    for j in range(width):
        if j in rows:
            continue
        v = 1 << j
        for i in sorted(rows):
            if (v & rows[i]).bit_count() % 2:
                v |= 1 << i
        result.append(v)
    return result


@cache
def geometry(n, m):
    result = []
    for coords, killed in restrictions(n):
        if not coords:
            continue
        inp = generators(coords)
        out = generators(a << j for a in inp for j in range(m))
        result.append((killed, len(out), tuple(inp), tuple(annihilator(out, n+m-1))))
    return result


@cache
def right_equations(inp, u, m, width):
    # A slice matrix supported on one left form u is obtained by applying an
    # output linear functional vanishing on (ker u intersect inp) times V.
    active = next(a for a in inp if (a & u).bit_count() % 2)
    ker = [a ^ active if (a & u).bit_count() % 2 else a for a in inp]
    dual = annihilator([a << j for a in ker for j in range(m)], width)
    right = [sum((((active << j) & h).bit_count() % 2) << j for j in range(m)) for h in dual]
    return tuple(annihilator(right, m))


def product_tensor(u, v, w, m, width):
    right = sum(w << (j*width) for j in members(v))
    return sum(right << (i*m*width) for i in members(u))


def check_profile(n, m, profile):
    width = n+m-1
    left_points = (1, 1 << (n-1), (1 << n)-1)
    right_points = (1, 1 << (m-1), (1 << m)-1)
    output_points = (1, 1 << (width-1), (1 << width)-1)
    multiplicity = Counter(profile)
    require(all(0 < a < 1 << n for a in profile), "invalid left form")
    require(all(p in multiplicity for p in left_points), "missing normalized anchor")
    distinct = sum(1 << u for u in multiplicity)
    repeats = [u for u in profile if multiplicity[u] > 1]
    duplicates = Counter(repeats)
    extra = [u for u, count in duplicates.items() for _ in range(count-1)]
    left_constraints = {u: set() for u in multiplicity}
    right_constraints = {u: set() for u in multiplicity}
    tight = set()
    for killed, h, inp, equations in geometry(n,m):
        inactive = (distinct & killed).bit_count() + sum(killed >> u & 1 for u in extra)
        count = len(profile)-inactive
        if count < h:
            return "output dimension"
        if count == h:
            for u in members(distinct & ~killed):
                tight.add(u)
                left_constraints[u].update(equations)
                right_constraints[u].update(right_equations(inp,u,m,width))
    affine_target = sum(product_tensor(1 << i, 1 << j, 1 << (i+j), m, width)
                        for i in range(n) for j in range(m))
    relaxation = {}
    for u, count in multiplicity.items():
        out = annihilator(left_constraints[u],width)
        right = annihilator(right_constraints[u],m)
        if u in tight and min(len(out),len(right)) < count:
            return "tight slot dimension"
        directions = annihilator([*left_constraints[u], *output_points],width)
        if u in left_points:
            index = left_points.index(u)
            v = right_points[index]
            if any((v & eq).bit_count()%2 for eq in right_constraints[u]):
                return "forced right form"
            # Evaluate the three coordinates of the anchor on the output.
            # At a rank-one slice in the chosen basis they give a unit vector.
            w0 = next((w for w in linear_span(out) if all(
                (w & eq).bit_count()%2 == (i==index) for i,eq in enumerate(output_points))), None)
            if w0 is None:
                return "forced output values"
            affine_target ^= product_tensor(u,v,w0,m,width)
            for w in directions:
                extend(relaxation, product_tensor(u,v,w,m,width))
            count -= 1
        if count:
            if u in tight and len(directions)<count:
                return "tight free outputs"
            for v in right:
                for w in directions:
                    extend(relaxation, product_tensor(u,v,w,m,width))
    if extend(relaxation,affine_target):
        return "coefficient outside span"
    return "passes relaxation"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left_width", type=int, choices=(3,4,5,6,7))
    parser.add_argument("right_width", type=int, choices=range(3,8))
    parser.add_argument("forms", nargs="+", type=int)
    args = parser.parse_args()
    print(check_profile(args.left_width,args.right_width,args.forms))
