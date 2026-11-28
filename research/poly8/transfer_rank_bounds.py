"""Check evaluation restrictions and compare their transferred P7 bounds.

The integer rank bounds come from the verified P6 result and the exact
argument in RANK.md. The optional P7 table is comparison data from Wang.
"""

import argparse
import ast
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import re

from minimum_word_cases import multiply
from verify_wang_p6 import read_archive, read_table, require, rref, verify
from wang_support import orbit, span


P7_SHA256 = "cb21e678dc4d27aa64d20529e9ce35dde54633c9756d1ca10f39fb900db496d1"
P7_PLACES = (1, 64, 127)
FACTORS = (2, 1, 3)


def check_factors(n, m):
    left_forms = (1, 1 << (n-1), (1 << n)-1)
    right_forms = (1, 1 << (m-1), (1 << m)-1)
    output_forms = (1, 1 << (n+m-2), (1 << (n+m-1))-1)
    for left, right, output in zip(left_forms, right_forms, output_forms):
        for i, j in product(range(n), range(m)):
            require((left >> i) & (right >> j) & 1 == (output >> (i+j)) & 1,
                    "evaluation tensor mismatch")
    for target, forms in ((n, left_forms), (m, right_forms)):
        for linear, factor in zip(forms, FACTORS):
            image = {multiply(a, factor) for a in range(1 << (target-1))}
            kernel = {a for a in range(1 << target) if not ((a & linear).bit_count() % 2)}
            require(image == kernel, "evaluation restriction mismatch")
    for f, g in product(FACTORS, repeat=2):
        for i, j in product(range(n-1), range(m-1)):
            require(multiply(f << i, g << j) == multiply(f,g) << (i+j),
                    "restricted convolution mismatch")


def compare(certificate):
    source = certificate.read_bytes()
    require(sha256(source).hexdigest() == P7_SHA256, "unexpected Wang P7 table hash")
    entries = read_table(Path("proofs/wang/cert_full_q02_n06.pb.txt"))
    p6 = verify(entries, read_archive(Path("proofs/wang/cert_full_q02_n06.btp"), len(entries)))
    p6[()] = 17  # independently checked by verify_rank6.py
    original = {}
    for block in source.decode().split("constrained_tensors {")[1:]:
        literal = re.search(r'(?m)^  constraints: (".*")$', block)
        bound = int(re.search(r"(?m)^  rank_lower_bound: (\d+)$", block)[1])
        vectors = ast.literal_eval("b" + literal[1]) if literal else ()
        for image in orbit(vectors, 7):
            original[rref(image)] = bound
    require(len(original) == 29212, "incomplete seven-term comparison table")

    changes = Counter()
    for rows, old in original.items():
        space = span(rows)
        best = old
        for p, f in zip(P7_PLACES, FACTORS):
            lowered = rref(sum(((a & (f << i)).bit_count() % 2) << i for i in range(6))
                           for a in rows)
            removed = int(p not in space) + int(any(q not in space for q in P7_PLACES if q != p))
            best = max(best, removed + p6[lowered])
        if best > old:
            changes[(len(rows), old, best)] += 1
    print(f"P7: {sum(changes.values())}/{len(original)} stronger restriction bounds")
    for (codim, old, new), count in sorted(changes.items()):
        print(f"input codimension={codim}: {old} -> {new}, subspaces={count}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wang-p7", type=Path)
    args = parser.parse_args()
    for n, m in product(range(2, 9), repeat=2):
        check_factors(n, m)
    print("evaluation restriction identities checked in widths 2..8")
    print("from verified R(P6)=17: R(6 x 7) >= 18 and R(P7) >= 19")
    print("from verified R(P7)>=21: R(7 x 8) >= 22 and R(P8) >= 23")
    if args.wang_p7:
        compare(args.wang_p7)


if __name__ == "__main__":
    main()
