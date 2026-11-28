"""Verify the XOR circuits and exercise their block placement on basis inputs."""

import argparse

from linear_circuit import Circuit, matrix_for
from verify import read_terms


def evaluate(circuit, inputs):
    signals = list(inputs)
    for a, b in circuit.gates:
        signals.append(signals[a] ^ signals[b])
    return [signals[i] for i in circuit.outputs]


def multiply(a, b):
    product = 0
    while a:
        lowest = a & -a
        product ^= b << (lowest.bit_length() - 1)
        a ^= lowest
    return product


def block_multiply(n, length, left, right, normal, extended, a, b):
    mask = (1 << length) - 1
    a_blocks = [(a >> (length*i)) & mask for i in range(n)]
    b_blocks = [(b >> (length*i)) & mask for i in range(n)]
    products = [multiply(x, y) for x, y in zip(evaluate(left, a_blocks),
                                               evaluate(right, b_blocks))]
    result = 0
    for j in range(length):
        lower = [(product >> j) & 1 for product in products]
        if j == length-1:
            coefficients = evaluate(normal, lower)
        else:
            upper = [(product >> (length+j)) & 1 for product in products]
            coefficients = evaluate(extended, lower + upper)
        for i, bit in enumerate(coefficients):
            result ^= bit << (length*i+j)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed")
    parser.add_argument("left")
    parser.add_argument("right")
    parser.add_argument("normal")
    parser.add_argument("extended")
    parser.add_argument("lengths", nargs="+", type=int)
    args = parser.parse_args()
    n, terms = read_terms(args.seed)
    circuits = [Circuit.read(path) for path in (args.left, args.right, args.normal, args.extended)]
    depths = [circuit.verify(*matrix_for(args.seed, kind))
              for circuit, kind in zip(circuits, ("left", "right", "R", "E"))]
    l, r, normal, extended = map(lambda c: len(c.gates), circuits)
    print(f"products={len(terms)} linear_cost={l+r+extended}m{normal-extended:+d} "
          f"linear_depths={depths}", flush=True)
    for length in args.lengths:
        if length < 1:
            parser.error("block lengths must be positive")
        width = n*length
        for i in range(width):
            for j in range(width):
                if block_multiply(n, length, *circuits, 1 << i, 1 << j) != 1 << (i+j):
                    raise RuntimeError(f"block length {length}, failed on coefficient pair {i},{j}")
        print(f"m={length} PASS all {width*width} coefficient pairs", flush=True)


if __name__ == "__main__":
    main()
