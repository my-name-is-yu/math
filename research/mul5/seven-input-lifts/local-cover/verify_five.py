#!/usr/bin/env python3
"""Match the reachable five-gate terminal manifest to independent flat witnesses.

Every supplied decomposition is evaluated on all 128 inputs, with free affine
output corrections. The enumeration and the reductions leading to its manifest
are in five_histories.cpp and PROOF.md, respectively.
"""
from functools import cache
import gzip
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify_lifts import MONOMIALS, PLANES, X, select, sums


@cache
def product(d):
    a,b = PLANES[d]
    return select(a,X) & select(b,X)


@cache
def target(q):
    return select(q,MONOMIALS)


def main(manifest):
    rows = [tuple(map(int,l.split())) for l in Path(manifest).read_text().splitlines()]
    assert len(set(rows)) == len(rows) == 11592
    remaining = set(rows)
    affine = set(sums(X + [(1<<128)-1]))
    with gzip.open(HERE/'five-products.txt.gz','rt') as records:
        for line in records:
            p,q,*blades = map(int,line.split())
            remaining.remove((p,q))
            assert 0 < len(blades) <= 5 and all(d in PLANES for d in blades)
            shadows = sums(blades)
            tables = sums([product(d) for d in blades])
            for t in (1,p,q):
                assert (tables[shadows.index(t)] ^ target(t)) in affine
    assert not remaining
    print('11,592 two-high terminal target spaces, each with a five-product '
          'certificate on all 128 assignments.')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('Pass the five-gate terminal manifest with Python assertions enabled.')
    main(sys.argv[1])
