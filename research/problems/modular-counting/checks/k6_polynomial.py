"""Polynomial permanent or symmetric hafnian mod 2^K, coefficients low first.

JSON stdin: {"kind":"haf","K":3,"A":[[[0],[2,1]],[[2,1],[0]]]}.
Output includes zero coefficients through the uniform degree bound.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial
from random import Random
import json
import sys

from k2_full import Meter
from k3_full import sample
from k4_packing import truncated_at_matrix


def haf_truncation(matrix, precision):
    n = len(matrix)
    m = n // 2
    difference = 0
    for j in range(m + 1):
        skew = [[0] * n for _ in range(n)]
        for a, b in combinations(range(n), 2):
            value = 2 * j * matrix[a][b] + int(a % 2 == 0 and b == a + 1)
            skew[a][b], skew[b][a] = value, -value
        term = sample(skew, precision, Counter())
        assert term is not None
        difference += (-1)**(m-j) * comb(m, j) * term
    value, remainder = divmod(difference, 2**m * factorial(m))
    assert remainder == 0
    return value


def solve(kind, K, A):
    n = len(A)
    if kind not in ('per', 'haf') or K < 1 or any(len(row) != n for row in A):
        raise ValueError("expected per/haf, positive K and square input")
    if kind == 'haf' and any(A[i][j] != A[j][i] for i,j in combinations(range(n),2)):
        raise ValueError("use identical coefficient lists on symmetric edges")
    d = max((len(f)-1 for row in A for f in row), default=0)
    d = max(d, 0)
    degree = d * (n if kind == 'per' else n//2)
    if not n:
        return [1]
    if kind == 'haf' and n % 2:
        return [0] * (degree+1)
    mask = (1 << K) - 1
    bits = 2 + 2*n*n + n*(K + n.bit_length() + (d+1).bit_length())
    slot = (bits + 7)//8
    bits = slot*8
    def pack(f):
        return int.from_bytes(b''.join((a & mask).to_bytes(slot, 'little') for a in f), 'little')
    matrix = [[pack(f) for f in row] for row in A]
    length = bits * (degree + 1)
    if kind == 'per':
        value = truncated_at_matrix(matrix, K, length, Meter())
    else:
        value = haf_truncation(matrix, K) % (1 << length)
    data = value.to_bytes(slot*(degree+1), 'little')
    base = 1 << bits
    result = []
    carry = 0
    for i in range(0, len(data), slot):
        word = int.from_bytes(data[i:i+slot], 'little') + carry
        carry = int(word >= base//2)
        result.append((word - carry*base) & mask)
    return result


def pairings(vertices):
    if not vertices:
        yield ()
    else:
        a, *rest = vertices
        for j,b in enumerate(rest):
            for pairs in pairings(rest[:j]+rest[j+1:]):
                yield ((a,b),) + pairs


def reference(kind,K,A):
    n = len(A)
    d = max([0]+[len(f)-1 for row in A for f in row])
    result = [0]*(1+d*(n if kind == 'per' else n//2))
    choices = (tuple(enumerate(p)) for p in permutations(range(n))) if kind == 'per' else pairings(range(n))
    for edges in choices:
        prod = [1]
        for i,j in edges:
            f = A[i][j] or [0]
            coeff = [0]*(len(prod)+len(f)-1)
            for a,x in enumerate(prod):
                for b,y in enumerate(f):
                    coeff[a+b] += x*y
            prod = coeff
        for a,x in enumerate(prod):
            result[a] += x
    return [x % (1 << K) for x in result]


def check():
    rng = Random(632)
    counts = Counter()
    def test(kind,K,A):
        actual = solve(kind,K,A)
        expected = reference(kind,K,A)
        assert actual == expected, (kind,K,A,actual,expected)
        counts[kind] += 1
    for kind in ('per','haf'):
        for n in range(7):
            for K in (1,2,3,4):
                for rep in range(3):
                    mat = [[[rng.randrange(-15,16) for _ in range(rng.randrange(5))] for j in range(n)] for i in range(n)]
                    if kind == 'haf':
                        for i,j in combinations(range(n),2):
                            mat[j][i] = mat[i][j]
                    if kind == 'per' and n >= 5 and K >= 3:
                        # Diagonal support limits the dense transfer in the quick suite.
                        mat = [[f if j == i else [] for j,f in enumerate(row)] for i,row in enumerate(mat)]
                    test(kind,K,mat)
        for K in (1,2,8,16):
            half = 1 << (K-1)
            f = [0,-half,half]
            mat = [[f]] if kind == 'per' else [[[],f],[f,[]]]
            test(kind,K,mat)
        # For per at K=1 the integer truncation is x-1.
        test(kind,1,[[[0,1],[1]],[[1],[1]]])
        high = [0]*257+[1]
        test(kind,16,[[[],high],[high,[]]])
        test(kind,3,[[[1,1]]*4 for _ in range(4)])
    print(dict(counts))


if __name__ == '__main__':
    if '--check' in sys.argv:
        check()
    else:
        print(json.dumps(solve(**json.load(sys.stdin))))
