"""Enumerate the normalized binary [12,5,5] code problem for the P5 lower bound.

This checks the finite lift enumeration and a chosen [7,4,3] residual code.
The argument reducing bilinear rank to codes and the normalization are in RANK.md.
"""

from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    # In the residual code the seven parity-check columns are 1,...,7.
    residual = [word for word in range(128)
                if not syndrome(word)]
    require(len(residual) == 16, "residual code dimension")
    basis = [word for word in residual if word in (7, 25, 42, 75)]
    require(len(basis) == 4 and len(set(sums(basis))) == 16, "residual basis")
    weights = [word.bit_count() for word in sums(basis)]
    require(min(weights[1:]) == 3, "residual minimum distance")

    # The minimum word occupies five positions. Add it to each lifted row
    # if needed to make the fifth position zero. The other four bits are free.
    counts = [0] * 15
    candidates = 0
    for rows in product(range(16), repeat=4):
        candidates += 1
        for column, (head, weight) in enumerate(zip(sums(rows)[1:], weights[1:])):
            w = head.bit_count()
            if weight + min(w, 5 - w) < 5:
                counts[column] += 1
                break
        else:
            raise ValueError(f"found a [12,5,5] code with head {rows}")
    require(candidates == 65536 and sum(counts) == candidates, "incomplete enumeration")
    print(f"NO [12,5,>=5] lift: {candidates} excluded, first failures={counts}")


def syndrome(word):
    result = 0
    for position in range(7):
        if (word >> position) & 1:
            result ^= position + 1
    return result


def sums(rows):
    result = [0]
    for row in rows:
        result += [old ^ row for old in result]
    return result


if __name__ == "__main__":
    main()
