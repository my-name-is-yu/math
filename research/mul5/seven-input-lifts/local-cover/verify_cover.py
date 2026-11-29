#!/usr/bin/env python3
"""Check constructive seven-input upper charts and every change of chart.

The certificate covers labeled slopes over all six-input representatives with
a supplied circuit of at most five products. The parent verify_slices.py checks
that every six-input restriction is represented. This checker handles neither
unrestricted gate histories nor the lower bound on the eight exceptional maps.
"""
from collections import Counter
from functools import cache
import gzip
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from verify_lifts import BASE, MONOMIALS, X, select, seven_forms, sums
from verify_slices import wedge


def records(name):
    with gzip.open(ROOT / name, 'rt') as f:
        return [json.loads(line) for line in f]


def tables():
    data = json.loads(gzip.decompress((ROOT.parent / 'six-input-cover.json.gz').read_bytes()))
    return {tuple(row['forms']): len(row['gates']) for row in data['circuits']}


@cache
def shifts(base):
    return sums([sum(sum(((q & wedge(1 << i, 1 << j)).bit_count() % 2) << j
                         for j in range(6)) << (6*k) for k,q in enumerate(base)) for i in range(6)])


@cache
def truth(base, slope):
    return tuple(select(q, MONOMIALS) for q in seven_forms(slope, base))


def check_change(src, dst, cols, rows, affine):
    points = sums(cols)
    assert len(cols) == 7 and set(points) == set(range(128))
    assert len(rows) == 3 and set(sums(rows)) == set(range(8))
    words = sums(truth(*src))
    for m, target in zip(rows, truth(*dst), strict=True):
        t = words[m]
        pulled = sum(((t >> p) & 1) << x for x,p in enumerate(points))
        assert (pulled ^ target) in affine


def main(binary, audit):
    cost = tables()
    records_ = records('lift-bases.jsonl.gz')
    bases = [tuple(row['forms']) for row in records_]
    assert len(set(bases)) == len(bases) == 136
    assert set(bases) == {t for t,k in cost.items() if k <= 5}
    tokens = [len(bases)]
    for b, row in zip(bases, records_, strict=True):
        tokens.extend([*b, len(row['bases'])])
        for witness in row['bases']:
            assert len(witness) == cost[b]
            tokens.extend([len(witness), *witness])
    output = subprocess.run([binary], input=' '.join(map(str,tokens)), text=True,
                            stdout=subprocess.PIPE, check=True).stdout
    holes = set()
    totals = {}
    for line in output.splitlines():
        tag, idx, *values = line.split()
        b = bases[int(idx)]
        if tag == 'H':
            s, = map(int, values)
            assert (b,s) not in holes
            holes.add((b,s))
        else:
            assert tag == 'C' and b not in totals
            totals[b] = tuple(map(int,values))
    assert set(totals) == set(bases)
    assert sum(c for c,h in totals.values()) == 712704
    assert len(holes) == sum(h for c,h in totals.values()) == 5582

    audit_tokens = []
    for b, row in zip(bases, records_, strict=True):
        missing = sorted(s for target,s in holes if target == b)
        audit_tokens.extend([*b, len(row['bases']), len(missing), *missing])
        for witness in row['bases']:
            audit_tokens.extend([len(witness), *witness])
    subprocess.run([audit], input=' '.join(map(str,audit_tokens)), text=True, check=True)

    known = {r['slope'] for r in map(json.loads,(ROOT.parent / 'exceptions.jsonl').read_text().splitlines())}
    affine = set(sums([*X,(1<<128)-1]))
    checked = set()
    result = Counter()
    for record in records('chart-changes.jsonl.gz'):
        assert len(record) == 18
        src = tuple(record[:3]), record[3]
        dst = tuple(record[4:7]), record[7]
        assert 0 <= src[1] < 1<<18 and 0 <= dst[1] < 1<<18
        assert src in holes and src not in checked
        checked.add(src)
        check_change(src, dst, record[8:15], record[15:18], affine)
        b,s = dst
        assert s == min(s ^ a for a in shifts(b))
        if b in totals:
            assert dst not in holes
            result['six'] += 1
        else:
            assert b == BASE and s in known
            result['exception'] += 1
    assert checked == holes and result == {'six': 5570, 'exception': 12}
    print('136 restriction charts, 35,651,584 labeled slopes, 712,704 shear classes.')
    print('Direct circuit on 707,122 classes; 5,570 changes to six-product charts; '
          '12 changes to constant-rank exceptions (counts are chart entries).')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('Pass the compiled cover_slopes and audit_slopes checkers with Python assertions enabled.')
    main(*sys.argv[1:])
