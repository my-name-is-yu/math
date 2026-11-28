"""Check every coefficient directly, independently of the search and its linear algebra."""

import argparse
from pathlib import Path


def read_terms(path):
    header, *rows = Path(path).read_text().splitlines()
    size, count = map(int, header.split())
    if size < 1 or count < 0 or len(rows) != count:
        raise ValueError("invalid size or term count")
    terms = []
    for row in rows:
        left, right, output = row.split()
        for bits, width in zip((left, right, output), (size, size, 2 * size - 1)):
            if len(bits) != width or set(bits) - {"0", "1"}:
                raise ValueError(f"invalid binary vector: {bits}")
        terms.append((left, right, output))
    return size, terms


def coefficient_errors(size, terms):
    errors = []
    for degree in range(2 * size - 1):
        for i in range(size):
            for j in range(size):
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
        size, terms = read_terms(path)
        errors = coefficient_errors(size, terms)
        total = (2 * size - 1) * size * size
        if errors:
            print(f"{path}: REJECT ({len(errors)}/{total} disagree, first (degree,i,j)={errors[0]})")
            failed = True
            continue
        print(f"{path}: PASS ({total}/{total}, {len(terms)} products)")
        if args.self_test:
            left, right, output = terms[0]
            mutated = [(left, right, str(1 - int(output[0])) + output[1:]), *terms[1:]]
            errors = coefficient_errors(size, mutated)
            if not errors:
                raise RuntimeError("modified construction incorrectly passed")
            print(f"{path}: mutation REJECT ({len(errors)}/{total} disagree)")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
