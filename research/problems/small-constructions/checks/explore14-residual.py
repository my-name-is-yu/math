"""Exact orbit blocks of the residual of the binary four-wire identity."""
from fractions import Fraction
from itertools import permutations, product
from math import comb

def coefficient(p):
    seen = set()
    lengths = []
    for i in range(4):
        if i not in seen:
            j = i
            length = 0
            while j not in seen:
                seen.add(j)
                length += 1
                j = p[j]
            lengths.append(length)
    return {(1,1,1,1):2, (1,3):-1, (2,2):-2, (4,):2}.get(tuple(sorted(lengths)), 0)

def rank(matrix):
    pivots = {}
    for row in matrix:
        v = list(map(Fraction, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j in pivots:
                scale = v[j]
                v = [a-scale*b for a,b in zip(v,pivots[j])]
            else:
                pivots[j] = [a/v[j] for a in v]
                break
    return len(pivots)

def block(word):
    words = sorted(set(permutations(word)))
    index = {w:i for i,w in enumerate(words)}
    m = [[0]*len(words) for _ in words]
    for i,w in enumerate(words):
        for p in permutations(range(4)):
            m[i][index[tuple(w[j] for j in p)]] += coefficient(p)
    return rank(m)

def main():
    cases = [(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,0,1,2),(0,1,2,3)]
    ranks = [block(w) for w in cases]
    assert ranks == [0,0,0,3,10]
    print("rational block ranks", ranks)
    for d in range(1,6):
        orbits = {tuple(sorted(w)) for w in product(range(d),repeat=4)}
        observed = sum(block(w) for w in orbits)
        assert observed == 9*comb(d,3)+10*comb(d,4)
        print("alphabet",d,"rank",observed)

if __name__ == "__main__":
    main()
