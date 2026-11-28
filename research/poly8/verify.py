"""Check every coefficient directly, independently of the search and its linear algebra."""

import argparse
from pathlib import Path


def read_convolution(path):
    header, *rows = Path(path).read_text().splitlines()
    fields = list(map(int, header.split()))
    if len(fields) == 2:
        size, count = fields
        right_size = size
    elif len(fields) == 3:
        size, right_size, count = fields
    else:
        raise ValueError("expected either size/count or left size/right size/count")
    if min(size, right_size) < 1 or count < 0 or len(rows) != count:
        raise ValueError("invalid size or term count")
    terms = []
    for row in rows:
        left, right, output = row.split()
        for bits, width in zip((left, right, output), (size, right_size, size + right_size - 1)):
            if len(bits) != width or set(bits) - {"0", "1"}:
                raise ValueError(f"invalid binary vector: {bits}")
        terms.append((left, right, output))
    return size, right_size, terms


def read_terms(path):
    size, right_size, terms = read_convolution(path)
    if size != right_size:
        raise ValueError("expected equal input widths")
    return size, terms


def coefficient_errors(size, terms, right_size=None):
    if right_size is None:
        right_size = size
    errors = []
    for degree in range(size + right_size - 1):
        for i in range(size):
            for j in range(right_size):
                actual = sum(
                    left[i] == right[j] == output[degree] == "1"
                    for left, right, output in terms
                ) % 2
                if actual != int(i + j == degree):
                    errors.append((degree, i, j))
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+")
    parser.add_argument("--self-test", action="store_true",
                        help="flip one reconstruction bit and require rejection")
    args = parser.parse_args()
    failed = False
    for path in args.files:
        size, right_size, terms = read_convolution(path)
        errors = coefficient_errors(size, terms, right_size)
        total = (size + right_size - 1) * size * right_size
        if errors:
            print(f"{path}: REJECT ({len(errors)}/{total} disagree, first (degree,i,j)={errors[0]})")
            failed = True
            continue
        print(f"{path}: PASS ({total}/{total}, {len(terms)} products)")
        if args.self_test:
            left, right, output = terms[0]
            mutated = [(left, right, str(1 - int(output[0])) + output[1:]), *terms[1:]]
            errors = coefficient_errors(size, mutated, right_size)
            if not errors:
                raise RuntimeError("modified construction incorrectly passed")
            print(f"{path}: mutation REJECT ({len(errors)}/{total} disagree)")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
