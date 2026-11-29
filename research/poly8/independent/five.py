"""Two independent lower-bound checks and a coefficient witness for P_5 over F_2."""
from itertools import product
from math import comb
from pathlib import Path

N = 5
BUDGET = 12
FORMS = range(1, 1 << N)
INPUTS = FORMS


def require(condition, message):
    if not condition:
        raise ValueError(message)


def griesmer(dimension, distance):
    return sum((distance + (1 << j) - 1) >> j for j in range(dimension))


def profile_exclusion():
    # A point has capacity one, and a line {v,w,v+w} has capacity two.
    # Thus a sorted list of distinct forms never contains a sum of two others.
    require(BUDGET - griesmer(4, 5) == 1, "point capacity")
    require(BUDGET - griesmer(3, 5) == 2, "line capacity")
    kernels = [sum(1 << f for f in FORMS if (a & f).bit_count() % 2 == 0)
               for a in INPUTS]
    leaves = survivors = 0

    def visit(available, chosen, mask):
        nonlocal leaves, survivors
        need = BUDGET - len(chosen)
        if need == 0:
            leaves += 1
            if all((mask & h).bit_count() <= BUDGET - N for h in kernels):
                survivors += 1
            return
        while available.bit_count() >= need:
            bit = available & -available
            available ^= bit
            v = bit.bit_length() - 1
            forbidden = sum(1 << (v ^ w) for w in chosen)
            visit(available & ~forbidden, (*chosen, v), mask | bit)

    visit(sum(1 << f for f in FORMS), (), 0)
    # Each coset {v : a.v = 1} contributes C(16,12) sum-free sets.
    # Two different such cosets intersect in only 8 points.
    require(leaves == len(kernels) * comb(16, BUDGET), "missing or extra sum-free profiles")
    require(survivors == 0, "profile exclusion failed")
    return leaves, survivors


def residual_exclusion():
    # Put the 7 parity-check columns in binary order 1,...,7. Information
    # positions are labels 3,5,6,7; each gives one generator with its checks.
    basis = []
    for label in (3, 5, 6, 7):
        word = 1 << (label - 1)
        for parity_label in (1, 2, 4):
            if label & parity_label:
                word |= 1 << (parity_label - 1)
        basis.append(word)
    residual = [0]
    for row in basis:
        residual += [w ^ row for w in residual]
    require(len(set(residual)) == 16 and min(w.bit_count() for w in residual[1:]) == 3,
            "incorrect residual basis")
    # In a lift, the fifth punctured position of each basis row can be
    # cleared using the all-one word on the five removed positions.
    survivors = 0
    for heads in product(range(16), repeat=4):
        head_words = [0]
        for head in heads:
            head_words += [w ^ head for w in head_words]
        # Each coset has heads h and its complement in five positions.
        if all(r.bit_count() + min(h.bit_count(), N - h.bit_count()) >= N
               for r, h in zip(residual[1:], head_words[1:])):
            survivors += 1
    require(survivors == 0, "residual-code exclusion failed")
    return 16**4, survivors


def read_witness():
    path = Path(__file__).resolve().parents[1] / "fixtures" / "p5-r13.txt"
    header, *lines = path.read_text().splitlines()
    require(header.split() == ["5", "13"] and len(lines) == 13, "witness dimensions")
    rows = []
    for line in lines:
        fields = line.split()
        require(tuple(map(len, fields)) == (5, 5, 9), "wrong field width")
        require(all(set(s) <= {"0", "1"} for s in fields), "nonbinary digit")
        rows.append(tuple(int(s[::-1], 2) for s in fields))
    return rows


def coefficient_failures(rows):
    failures = []
    for i, j in product(range(N), repeat=2):
        result = 0
        for left, right, out in rows:
            if left & (1 << i) and right & (1 << j):
                result ^= out
        for k in range(2 * N - 1):
            if ((result >> k) & 1) != int(k == i + j):
                failures.append((i, j, k))
    return failures


def main():
    print("12-slot sum-free profiles and survivors:", *profile_exclusion(), flush=True)
    print("12-slot residual-code lifts and survivors:", *residual_exclusion())
    rows = read_witness()
    require(not coefficient_failures(rows), "13-term witness does not multiply")
    # Row one is the constant-coefficient product. Change only its constant output.
    left, right, out = rows[0]
    rows[0] = (left, right, out ^ 1)
    require(coefficient_failures(rows) == [(0, 0, 0)], "single-bit corruption undetected")
    print("13-term witness: 225 identities; corruption rejected at (0, 0, 0)")


if __name__ == "__main__":
    main()
