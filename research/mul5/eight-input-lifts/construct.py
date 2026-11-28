#!/usr/bin/env python3
"""Emit and check seven affine products for an arbitrary 21-bit labeled slope.

The construction transports an upper certificate. Optimality needs the bound
on the seven-input slice and is outside this program's verification scope.
"""
import argparse
from collections import deque
import json

from verify_lifts import (GENERATORS, HERE, action, output_mask, packed, parity,
                          reduce_slope, shear_basis, sums, target, verify_table)


def shear_slopes():
    result = {}
    for t in range(128):
        tags = [target(0, t ^ (1 << j)) ^ target(0, t) ^ target(0, 1 << j)
                for j in range(7)]
        rows = [sum((tag >> i & 1) << j for j, tag in enumerate(tags)) for i in range(3)]
        result[packed(rows)] = t
    return result


def transform(row, cols, output, t):
    """Substitute (x,z) ↦ (Mx+tz,z), then correct the free affine readout."""
    def pull(mask):
        low = sum(parity(mask & col) << j for j, col in enumerate(cols))
        return low | ((parity(mask & t) ^ (mask >> 7)) << 7)

    gates = [[pull(a), pull(b)] for a, b in row['gates']]
    gate_columns = []
    for j in range(7):
        col = sum((mask >> (8+j) & 1) << i for i, mask in enumerate(row['outputs']))
        gate_columns.append(output_mask(output, col))
    outputs = []
    for i in range(3):
        m = 0
        for j, ((a, b), col) in enumerate(zip(gates, gate_columns)):
            if col >> i & 1:
                m ^= (1 << (8+j)) | (a & b)
        outputs.append(m)
    return gates, outputs


def construct(slope):
    if not 0 <= slope < 1 << 21:
        raise ValueError('The slope must fit in 21 bits')
    rows = {row['slope']:row for row in json.loads((HERE/'upper.json').read_text())}
    basis = shear_basis()
    goal = reduce_slope(slope, basis)
    unit = tuple(1 << i for i in range(7))
    # Generate the small matrix group explicitly, retaining the two actual
    # changes of basis. The inverse slope action identifies a certificate.
    todo = deque([(unit,(1,2,4))])
    seen = set(todo)
    shifts = shear_slopes()
    while todo:
        cols, out = todo.popleft()
        inverse_columns = sums(cols)
        inverse = [inverse_columns.index(1 << j) for j in range(7)]
        output_points = [output_mask(out,x) for x in range(8)]
        inverse_rows = [sum((output_points.index(1 << j) >> i & 1) << j
                            for j in range(3)) for i in range(3)]
        anchor = reduce_slope(action(inverse, inverse_rows, goal), basis)
        if anchor in rows:
            # t first acts in source coordinates. The induced slope change in
            # destination coordinates is the transported polar difference.
            raw = action(cols,out,anchor)
            old_shift = action(inverse,inverse_rows,raw ^ slope)
            gates, outputs = transform(rows[anchor],cols,out,shifts[old_shift])
            record = dict(slope=slope, gates=gates, outputs=outputs)
            verify_table(record)
            return record
        for M, g in GENERATORS:
            new_cols = tuple(inverse_columns[c] for c in M)
            new_out = tuple(sums(out)[r] for r in g)
            item = new_cols, new_out
            if item not in seen:
                seen.add(item)
                todo.append(item)
    raise ValueError('Certificate orbit missing')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('slope',type=lambda v:int(v,0))
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    print(json.dumps(construct(args.slope)))
