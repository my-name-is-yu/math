"""Check the composed 96- and 128-term gate circuits symbolically.
Scope uses the pinned Find–Peralta base SLP archive and the saved 8-way XOR gates.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import tarfile

from linear_circuit import Circuit, matrix_for

ARCHIVE_SHA = "b2b6047cc6e191eac58be51284a1dd8b1954a277d4d76884925f89e3c5f3cf1c"
BASE_GATES = {12: 207, 16: 349}


def read_base(archive, m):
    with tarfile.open(archive) as source:
        text = source.extractfile(f"BinPolMult/s_{m}_m_6.opt.rem").read().decode("ascii")
    header, *lines = text.splitlines()
    if header != f"{BASE_GATES[m]} gates":
        raise ValueError("unexpected published gate count")
    start, end = lines.index("begin"), lines.index("end")
    rows = []
    for line in lines[start+1:end]:
        name, rhs = line.split(" = ")
        args = rhs.split()
        if len(args) != 1 and (len(args) != 3 or args[1] not in ("+", "x")):
            raise ValueError("unexpected published instruction")
        rows.append((name, args))
    actual = sum(len(args) == 3 for _, args in rows)
    if actual != BASE_GATES[m]:
        raise ValueError(f"published header count differs from executable gates ({actual})")
    return rows, actual


def outer(left, right, width):
    value = 0
    while left:
        bit = left & -left
        value ^= right << (width*(bit.bit_length()-1))
        left ^= bit
    return value


def run_base(rows, left, right, width):
    values = {f"A{i}": (a, 0, 0) for i, a in enumerate(left)}
    values.update({f"B{i}": (0, b, 0) for i, b in enumerate(right)})
    for name, args in rows:
        a = values[args[0]]
        if len(args) == 1:
            values[name] = a
            continue
        b = values[args[2]]
        if args[1] == "+":
            values[name] = tuple(x ^ y for x, y in zip(a, b))
        else:
            if a[2] or b[2] or (a[0] and a[1]) or (b[0] and b[1]) or (a[0] and b[0]) or (a[1] and b[1]):
                raise ValueError("AND gate is not a product of separated linear forms")
            values[name] = (0, 0, outer(a[0], b[1], width) ^ outer(b[0], a[1], width))
    outputs = [values[f"C{i}"] for i in range(len(left)+len(right)-1)]
    if any(a or b for a, b, _ in outputs):
        raise ValueError("base circuit has a linear output term")
    return [c for _, _, c in outputs]


def expected(width):
    result = [0]*(2*width-1)
    for i in range(width):
        for j in range(width):
            result[i+j] |= 1 << (i*width+j)
    return result


def run_xors(circuit, inputs):
    signals = list(inputs)
    for a, b in circuit.gates:
        signals.append(signals[a] ^ signals[b])
    return [signals[i] for i in circuit.outputs]


def verify(archive, m, expected_gates):
    rows, base_gates = read_base(archive, m)
    if run_base(rows, [1 << i for i in range(m)], [1 << i for i in range(m)], m) != expected(m):
        raise ValueError("published base coefficient mismatch")
    t, r, e = [Circuit.read(f"circuits/jet8-{name}.xor") for name in "TRE"]
    for circuit, kind in zip((t, r, e), ("left", "R", "E")):
        circuit.verify(*matrix_for("fixtures/p8-jets-r26.txt", kind))
    width = 8*m
    columns = [run_xors(t, [1 << (block*m+j) for block in range(8)]) for j in range(m)]
    inputs = list(zip(*columns))
    child = [run_base(rows, block, block, width) for block in inputs]
    outputs = [0]*(2*width-1)
    cost = 2*m*len(t.gates) + len(child)*base_gates
    for j in range(m):
        signals = [polynomial[j] for polynomial in child]
        if j == m-1:
            outputs_j = run_xors(r, signals)
            cost += len(r.gates)
        else:
            signals.extend(polynomial[m+j] for polynomial in child)
            outputs_j = run_xors(e, signals)
            cost += len(e.gates)
        for block, value in enumerate(outputs_j):
            outputs[block*m+j] = value
    if outputs != expected(width) or cost != expected_gates:
        raise ValueError("assembled output or gate count differs")
    print(f"M({width}) <= {cost}: independently checked {width**2*(2*width-1)} coefficients")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    if sha256(args.archive.read_bytes()).hexdigest() != ARCHIVE_SHA:
        raise ValueError("base archive SHA-256 mismatch")
    verify(args.archive, 12, 6942)
    verify(args.archive, 16, 11166)


if __name__ == "__main__":
    main()
