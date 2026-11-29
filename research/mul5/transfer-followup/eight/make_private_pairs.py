"""Produce flat coefficient tables from the six-input upper certificates."""
from argparse import ArgumentParser
from pathlib import Path
import json


def lift_form(word):
    from itertools import combinations
    old = tuple(combinations(range(6), 2))
    new = tuple(combinations(range(8), 2))
    return sum((word >> i & 1) << new.index(pair) for i, pair in enumerate(old))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('base', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    with args.destination.open('w') as output:
        for line in args.base.read_text().splitlines():
            base = json.loads(line)
            # Input bits 6 and 7 were inserted before the gate coordinates.
            masks = [(m & 63) | ((m >> 6) << 8) for m in base['outputs']]
            gates = base['gates'] + [[64, 128]]
            private = 1 << (7 + len(gates))
            for col in range(1, 8):
                lifted = {
                    'base': base['forms'],
                    'column': col,
                    'forms': [lift_form(w) | (((col >> i) & 1) << 27)
                              for i, w in enumerate(base['forms'])],
                    'gates': gates,
                    'outputs': [m ^ (private if col & (1 << i) else 0)
                                for i, m in enumerate(masks)],
                }
                output.write(json.dumps(lifted, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
