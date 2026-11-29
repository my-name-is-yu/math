"""Independently replay Wang's F2 six-term full-product lower-bound certificate.

The checker rebuilds the convolution tensor and the constraint orbits. It
uses only the Python standard library and ignores the generator's symmetry
witness labels and upper bounds. The proof rules and the flattening substitution are explained in RANK.md.
"""

import argparse
import ast
from collections import Counter
import gzip
from pathlib import Path
import re
import struct

from minimum_word_cases import check_symmetries, multiply
from symmetries import reverse, shift_form


N = 6
RULES = ("flatten_matrix", "forced_product", "degenerate", "backtracking")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rref(rows):
    pivots = {}
    for value in rows:
        for leading in sorted(pivots, reverse=True):
            if value & (1 << leading):
                value ^= pivots[leading]
        if value:
            leading = value.bit_length()-1
            for i in pivots:
                if pivots[i] & (1 << leading):
                    pivots[i] ^= value
            pivots[leading] = value
    return tuple(pivots[i] for i in sorted(pivots))


def orbit(rows):
    start = rref(rows)
    seen, stack = {start}, [start]
    while stack:
        current = stack.pop()
        for action in (reverse, shift_form):
            image = rref(action(x, N) for x in current)
            if image not in seen:
                seen.add(image)
                stack.append(image)
    return seen


def read_table(path):
    header, *blocks = path.read_text().split("\nconstrained_tensors {\n")
    fields = dict(re.findall(r"(?m)^(\w+): (.*)$", header))
    require(fields == dict(problem_name='"full_q02_n06"', characteristic="2", extension_degree="1",
                           na="6", nb="6", nc="11"), "wrong tensor header")
    entries = []
    for order, block in enumerate(blocks):
        def number(label, default=None):
            values = re.findall(rf"(?m)^ +{label}: (\d+)$", block)
            require(len(values) <= 1, f"duplicate {label} field")
            if not values:
                require(default is not None, f"missing {label} field")
                return default
            return int(values[0])

        require(number("index", 0) == order, "incorrect orbit index")
        encoded = re.findall(r'(?m)^  constraints: (".*")$', block)
        require(len(encoded) <= 1, "duplicate constraint field")
        cols = tuple(ast.literal_eval("b" + encoded[0])) if encoded else ()
        require(all(0 < c < 64 for c in cols) and rref(cols) == cols, "invalid RREF constraint")
        rank = number("rank_lower_bound")
        kinds = [rule for rule in RULES if f"    {rule}_proof {{" in block]
        require(len(kinds) == 1, "missing or ambiguous proof rule")
        rule = kinds[0]
        detail = {
            "flatten_matrix": None,
            "forced_product": "projection_type",
            "degenerate": "extra_constraint",
            "backtracking": "proof_size",
        }[rule]
        entries.append((cols, rank, rule, number(detail, 0) if detail else 0))
    return entries


def read_archive(path, expected):
    data = path.read_bytes()
    require(data[:8] == b"BTPARCH\0", "wrong proof archive magic")
    version, count = struct.unpack_from("<IQ", data, 8)
    require(version == 2 and count == expected, "wrong archive size or version")
    records = []
    position = 20
    for _ in range(count):
        size, = struct.unpack_from("<Q", data, position)
        position += 8
        require(size <= len(data)-position, "short archive record")
        records.append(data[position:position+size])
        position += size
    require(position == len(data), "trailing archive bytes")
    return records


def tensor_slices(constraints, axis):
    """Return one matrix per slice, indexed in cyclic axis order."""
    sizes = (N, N, 2*N-1)
    pivot = {r.bit_length()-1: r for r in constraints}
    matrices = [0] * sizes[axis]
    b, c = (axis+1) % 3, (axis+2) % 3
    for i in range(N):
        if i in pivot:
            continue
        a = 1 << i
        for k, row in pivot.items():
            if (row >> i) & 1:
                a |= 1 << k
        for j in range(N):
            word = multiply(a, 1 << j)
            while word:
                low = word & -word
                coords = (i, j, low.bit_length()-1)
                matrices[coords[axis]] ^= 1 << (coords[b]*sizes[c]+coords[c])
                word ^= low
    return matrices, sizes[b], sizes[c]


def flattened_at_least(rows, height, width, bound):
    if len(rref(rows)) >= bound:
        return True
    secondary, tertiary = [0]*height, [0]*width
    for index, matrix in enumerate(rows):
        while matrix:
            bit = matrix & -matrix
            i,j = divmod(bit.bit_length()-1, width)
            secondary[i] |= 1 << (width*index+j)
            tertiary[j] |= 1 << (height*index+i)
            matrix ^= bit
    return len(rref(secondary)) >= bound or len(rref(tertiary)) >= bound


def check_trace(constraints, bound, trace, stated_count, verified):
    require(bool(trace) and bound > 0, "missing backtracking trace")
    body = gzip.decompress(trace)
    count, = struct.unpack_from("<Q", body)
    require(count == stated_count and len(body) == 8+13*count, "backtracking record length")
    depths = body[8:8+count]
    masks = struct.unpack_from(f"<{count}I", body, 8+count)
    # Witness labels are unnecessary, since we check every symmetry image.
    pivot_mask = sum(1 << (row.bit_length()-1) for row in constraints)
    representatives = [a for a in range(1, 64) if not a & pivot_mask]
    leaf = 0

    def visit(path, limit):
        nonlocal leaf
        require(leaf < count and len(path) <= depths[leaf] < bound, "uncovered backtracking node")
        if len(path) == depths[leaf]:
            selection = masks[leaf]
            require(bool(path) and selection.bit_length() == len(path), "invalid subset of DFS path")
            extra = tuple(x for i, x in enumerate(path) if (selection >> i) & 1)
            restricted = rref((*constraints, *extra))
            require(len(restricted) > len(constraints), "leaf did not add a constraint")
            require(restricted in verified and verified[restricted] + len(extra) >= bound,
                    "substitution leaf bound is too small")
            leaf += 1
            return
        for i in range(limit+1):
            visit((*path, representatives[i]), i)

    require(bool(representatives), "no canonical surviving first form")
    visit((), len(representatives)-1)
    require(leaf == count, "unconsumed substitution records")
    return leaf


def verify(entries, archives):
    verified = {}
    rules = Counter()
    backtracking_leaves = 0
    for dim in range(N, -1, -1):
        current = {}
        for idx, (constraint, lower, rule, auxiliary) in enumerate(entries):
            if len(constraint) != dim:
                continue
            require(0 <= lower <= 36, "invalid proved rank")
            rules[rule] += 1
            if rule in ("flatten_matrix", "forced_product"):
                # For this fixed certificate, flattening proves every bound
                # labeled forced-product as well. Recompute it directly.
                tensor, height, width = tensor_slices(constraint, 0)
                require(flattened_at_least(tensor, height, width, lower), "flattening rank too small")
            elif rule == "degenerate":
                require(0 < auxiliary < 64, "invalid degeneracy constraint")
                imposed = rref((*constraint, auxiliary))
                require(len(imposed) == dim+1 and verified.get(imposed, -1) >= lower,
                        "degenerate restriction bound too small")
            else:
                backtracking_leaves += check_trace(constraint, lower, archives[idx], auxiliary, verified)
            images = orbit(constraint)
            require(not images.intersection(current), "duplicate orbit")
            current.update(dict.fromkeys(images, lower))
        verified.update(current)
    require(len(verified) == 2825 and verified.get(()) == 16, "P6 table or main bound incomplete")
    print(f"Wang P6: {len(entries)} orbit proofs, {len(verified)} subspaces; "
          f"{backtracking_leaves} substitution leaves; "
          f"full tensor >= {verified[()]}; {dict(rules)}", flush=True)
    return verified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--self-test", action="store_true", help="raise an elementary claim and require rejection")
    args = parser.parse_args()
    check_symmetries(N)
    entries = read_table(args.certificate)
    archives = read_archive(args.archive, len(entries))
    verify(entries, archives)
    if args.self_test:
        bad = entries.copy()
        rows, _, rule, detail = bad[0]
        bad[0] = (rows, 1, rule, detail)
        try:
            verify(bad, archives)
        except ValueError as error:
            print(f"mutated Wang proof rejected: {error}")
        else:
            raise ValueError("mutated Wang proof unexpectedly passed")


if __name__ == "__main__":
    main()
