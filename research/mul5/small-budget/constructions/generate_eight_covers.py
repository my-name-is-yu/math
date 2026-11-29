"""Generate literal flat circuits for translated eight-input charts."""
import itertools
import json
from pathlib import Path
import subprocess
import sys

from generate_chart import combination, linear, product


def main(binary):
    data = json.loads(Path(__file__).with_name("charts.json").read_text())
    classes = data["charts"][1]["classes"]
    prefix = [product(linear(a), linear(b)) for a, b in data["prefix"]]
    edges = [product(linear(a), linear(b)) for a, b in data["edges"]]
    lows = [[product(linear(l), linear(r)) ^ combination(edges, corr)
             for _, _, l, r, corr in rows] for rows in classes]
    pairs = [(1 << i) | (1 << j) for i, j in itertools.combinations(range(8), 2)]
    cases = []
    for a, b in itertools.combinations(range(1, 16), 2):
        if (a ^ b) < b:
            continue
        for c in range(1, 16):
            targets = prefix + [lows[0][0] ^ lows[0][j] for j in (a, b)]
            targets.append(lows[1][0] ^ lows[1][c])
            cases.append(([a, b, c], targets))
    def symbol(form):
        return sum(1 << i for i, pair in enumerate(pairs) if pair in form)
    request = "".join(" ".join(str(symbol(f)) for f in target)+"\n" for _, target in cases)
    response = subprocess.run([binary], input=request, text=True, capture_output=True, check=True)
    lines = response.stdout.splitlines()
    assert len(lines) == len(cases)
    for (parameters, targets), line in zip(cases, lines):
        if line == "-":
            print(json.dumps([parameters, None], separators=(",", ":")))
            continue
        masks = list(map(int, line.split()))
        gates = list(zip(masks[::2], masks[1::2]))
        functions = [product(linear(a), linear(b)) for a, b in gates]
        outputs = []
        for target in targets:
            for gate_mask in range(1 << len(gates)):
                remainder = combination(functions, gate_mask) ^ target
                if all(x.bit_count() == 1 for x in remainder):
                    outputs.append(sum(remainder) | (gate_mask << 8))
                    break
            else:
                raise ValueError("target outside supplied span")
        print(json.dumps([parameters, [gates, outputs]], separators=(",", ":")))


if __name__ == "__main__":
    main(sys.argv[1])
