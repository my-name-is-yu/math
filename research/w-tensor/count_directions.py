"""Enumerate necessary direction-multiplicity conditions at r=15.

It enumerates the specified integer multiplicities. Realizability of the tables over a field is outside the check.
"""

from collections import Counter
from itertools import permutations


def compositions(total, length, lower=0, upper=None):
    if upper is None:
        upper = total
    if length == 1:
        if lower <= total <= upper:
            yield (total,)
        return
    for first in range(max(lower, total - (length - 1) * upper),
                       min(upper, total - (length - 1) * lower) + 1):
        for rest in compositions(total - first, length - 1, lower, upper):
            yield (first,) + rest


def residual_tables(rows, columns):
    if len(rows) == 1:
        yield (columns,)
        return
    for row in compositions(rows[0], len(columns)):
        if all(x <= cap for x, cap in zip(row, columns)):
            rest_columns = tuple(cap - x for x, cap in zip(row, columns))
            for rest in residual_tables(rows[1:], rest_columns):
                yield (row,) + rest


def candidates(m, n, r=15):
    # Move the actual zero-contraction matching onto the diagonal, then allow
    # every diagonal entry to be exceptional. Sort rows with paired columns.
    threshold = r - 8
    for rows in compositions(r, m, lower=1, upper=threshold):
        if rows != tuple(sorted(rows)):
            continue
        for columns in compositions(r, n, lower=1, upper=threshold):
            minimum = tuple(
                tuple(0 if i == j else max(0, rows[i] + columns[j] - threshold)
                      for j in range(n))
                for i in range(m)
            )
            free_rows = tuple(rows[i] - sum(minimum[i]) for i in range(m))
            free_columns = tuple(columns[j] - sum(row[j] for row in minimum)
                                 for j in range(n))
            if min(free_rows + free_columns) < 0:
                continue
            for extra in residual_tables(free_rows, free_columns):
                yield tuple(tuple(a + b for a, b in zip(base, increment))
                            for base, increment in zip(minimum, extra))


def canonical_table(table):
    m, n = len(table), len(table[0])
    return min(
        tuple(tuple(table[i][j] for j in order + tuple(range(m, n))) for i in order)
        for order in permutations(range(m))
    )


def survivors(table, i, j):
    return sum(value for p, row in enumerate(table) for q, value in enumerate(row)
               if p != i and q != j)


def admissible_full_matrix_span(table):
    # A size-eight surviving set is independent. Its killed cell
    # matrices must span the three-dimensional row/column hyperplane.
    m, n = len(table), len(table[0])
    for i in range(m):
        for j in range(n):
            if i == j or survivors(table, i, j) != 8:
                continue
            row_arm = sum(table[i][q] > 0 for q in range(n) if q != j)
            col_arm = sum(table[p][j] > 0 for p in range(m) if p != i)
            if not (row_arm and col_arm and (table[i][j] or row_arm > 1 or col_arm > 1)):
                return False
    return True


if __name__ == "__main__":
    for m, n in ((3, 3), (3, 4), (4, 4)):
        tables = {canonical_table(table) for table in candidates(m, n)}
        remaining = {table for table in tables if admissible_full_matrix_span(table)}
        tight = Counter(
            sum(i != j and survivors(table, i, j) == 8 for i in range(m) for j in range(n))
            for table in remaining
        )
        print(f"{m}×{n}: {len(tables)} after counting, {len(remaining)} after span test")
        print(f"  tight nonexceptional contractions (number: tables): {dict(sorted(tight.items()))}")
        if m == 3:
            for table in sorted(remaining):
                print(f"  {table}")
