"""Write coefficient tables for the translated products in the two charts."""
import json
import sys


def product(left, right):
    result = set()
    for a in left:
        for b in right:
            result ^= {a | b}
    return result


def linear(mask):
    return {1 << i for i in range(mask.bit_length()) if mask >> i & 1}


def combination(forms, mask):
    result = set()
    for i, form in enumerate(forms):
        if mask >> i & 1:
            result ^= form
    return result


def chart(n, prefix, edges):
    # Pair symbols are u+v, u+w and w. The third seven-input pair uses u.
    classes = [(3, 5, 16, 32), (3, 4, 16 if n == 7 else 128, 64)]
    if n == 7:
        classes.append((3, 1, 16, 32 ^ 64))

    tables = []
    for p, q, left_tail, right_tail in classes:
        u, v = combination(prefix, p), combination(prefix, q)
        anchor = product(u ^ linear(left_tail), v ^ linear(right_tail))
        high = {x for x in anchor if x.bit_count() > 2}
        rows = []
        for l in range(16):
            for m in range(16):
                left, right = left_tail ^ l, right_tail ^ m
                values = product(u ^ linear(left), v ^ linear(right))
                residual = values ^ high ^ product(linear(left), linear(right))
                if residual <= set(edges):
                    correction = sum(1 << i for i, x in enumerate(edges) if x in residual)
                    rows.append([left | (p << n), right | (q << n), left, right, correction])
        tables.append(rows)
    return {"inputs": n, "classes": tables}


def selected_example(data):
    classes = data["charts"][1]["classes"]
    selection = [[1, 15, 2], [8, 12]]
    rows = [group[j] for group, indices in zip(classes, selection) for j in indices]
    general_gates = data["prefix"] + [row[:2] for row in rows]
    flat_gates = data["edges"] + [row[2:4] for row in rows]
    general_outputs = [1, 2, 4]
    flat_outputs = [1, 8, 15]
    for i, j in [(0, 1), (0, 2), (3, 4)]:
        general_outputs.append((1 << (3+i)) ^ (1 << (3+j)))
        flat_outputs.append(rows[i][4] ^ rows[j][4] ^ (1 << (4+i)) ^ (1 << (4+j)))
    return {
        "inputs": 8, "rows": dict(zip(["A", "B"], selection)),
        "general": {"gates": general_gates, "outputs": [x << 8 for x in general_outputs]},
        "flat": {"gates": flat_gates, "outputs": [x << 8 for x in flat_outputs]},
    }


if __name__ == "__main__":
    prefix_factors = [(1, 2), (4, 8), (5, 10)]
    edges = [(1, 2), (1, 8), (2, 4), (4, 8)]
    prefix = [product(linear(a), linear(b)) for a, b in prefix_factors]
    charts = [chart(n, prefix, [a | b for a, b in edges]) for n in (7, 8)]
    data = {"prefix": prefix_factors, "edges": edges, "charts": charts}
    if sys.argv[1:] == ["--selected"]:
        print(json.dumps(selected_example(data), indent=2))
    elif not sys.argv[1:]:
        print(json.dumps(data, separators=(",", ":")))
    else:
        raise SystemExit("usage: generate_chart.py [--selected]")
