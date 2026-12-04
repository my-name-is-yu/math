"""Classify six-site binary MDS inputs and their two-term deletions at the 012|345 cut."""
import argparse
from collections import Counter
from itertools import permutations, combinations, product
from operator import xor
from functools import reduce
from b18_finite import rank
from b18_quotient import mul

FOURIER = ((1,1,1),(1,2,3),(1,3,2))


def linear(row,x):
    return reduce(xor,map(mul,row,x),0)


def codeword(x):
    return x + tuple(linear(row,x) for row in FOURIER)


def images():
    first = list(permutations(range(3)))
    last = list(permutations(range(3,6)))
    basis = [codeword(tuple(int(i==j) for i in range(3))) for j in range(3)]
    words = list(product((1,2,3),repeat=6))
    index = {w:i for i,w in enumerate(words)}
    maps=[]
    for front,back in product(first,last):
        for perm in (front+back,back+front):
            for power in (1,2):
                columns=[tuple((w[j] if power==1 else mul(w[j],w[j]))
                               for w in basis) for j in perm]
                for head in product((1,2,3),repeat=3):
                    incols=[tuple(mul(scale,c) for c in col) for scale,col in zip(head,columns)]
                    tail=[]
                    for i,row in enumerate(FOURIER):
                        expected=tuple(linear(row,(c[j] for c in incols)) for j in range(3))
                        scale=next((s for s in (1,2,3)
                                    if tuple(mul(s,c) for c in columns[i+3])==expected),None)
                        if scale is None:
                            break
                        tail.append(scale)
                    if len(tail)!=3:
                        continue
                    scales=(*head,*tail)
                    permutation=[]
                    for w in words:
                        result=tuple(mul(s,w[j] if power==1 else mul(w[j],w[j])) for s,j in zip(scales,perm))
                        permutation.append(index[result])
                    maps.append(permutation)
    return maps


def pure_word(w):
    return sum(1<<s for s in range(1<<len(w))
               if all((v>>((s>>i)&1))&1 for i,v in enumerate(w)))


def classify():
    # Projecting the code onto any three coordinates is bijective. In
    # systematic form every 2x2 binary block is invertible. Normalize the
    # first row/column using local invertibles, then enumerate the four others.
    gl=[(a,b) for a in (1,2,3) for b in (1,2,3) if a!=b]
    identity=(1,2)
    matrices=[]
    starts=[(1,2),(4,8),(16,32)]
    for a,b,c,d in product(gl,repeat=4):
        blocks=((identity,identity,identity),(identity,a,b),(identity,c,d))
        pair_rows=starts+[tuple(sum(((block[j//2][j%2]>>k)&1)<<j for j in range(6)) for k in range(2))
                         for block in blocks]
        if all(rank([v for i in triple for v in pair_rows[i]])==6 for triple in combinations(range(6),3)):
            matrices.append((a,b,c,d))
    assert len(matrices)==2
    print('normalized block choices:',matrices)


def run(path):
    classify()
    code=[codeword(x) for x in product(range(4),repeat=3)]
    offsets=Counter(sum(all(v!=w for v,w in zip(word,(0,0,0)+tail)) for word in code)
                    for tail in product(range(4),repeat=3))
    assert offsets == {11:45,12:18,18:1}
    print('number of nonzero terms across the 64 offset cosets:',sorted(offsets.items()))
    perms=images()
    assert len(set(map(tuple,perms)))==len(perms)
    words=list(map(pure_word,product((1,2,3),repeat=6)))
    # Independently check each action against an explicit decomposition of q.
    half_words=[pure_word(w) for w in product((1,2,3),repeat=3)]
    split_terms=((0x30,0x0c),(1,0x80),(0x33,0x22),(2,1),(0x0c,0x30),
                 (0x0f,0x0a),(0x40,2),(0x80,0x40),(0x50,0xf0),(0x44,0xcc),(0xaa,0x55))
    encoded=[sum(v<<(8*j) for j in range(8) if (u>>j)&1) for u,v in split_terms]
    assert all(u in half_words and v in half_words for u,v in split_terms)
    target=0x153e6ff67bde7ca8
    # Test both conventional choices for the bit layout of the certificate.
    if reduce(xor,encoded)!=target:
        encoded=[sum(u<<(8*j) for j in range(8) if (v>>j)&1) for u,v in split_terms]
    assert reduce(xor,encoded)==target
    term_indices=[words.index(v) for v in encoded]
    assert all(reduce(xor,(words[p[i]] for i in term_indices))==target for p in perms)
    print('explicit 11-term sum and all symmetry actions verified')
    done=set()
    counts=Counter()
    reps=[]
    for a,b in combinations(range(729),2):
        if (a,b) in done:
            continue
        orbit={tuple(sorted((p[a],p[b]))) for p in perms}
        assert not (done & orbit)
        done.update(orbit)
        counts[len(orbit)] += 1
        reps.append(words[a]^words[b])
    assert len(done)==729*728//2
    print('symmetries preserving bipartition',len(perms),'pair orbits',len(reps),'histogram',sorted(counts.items()))
    if path:
        with open(path,'w') as out:
            out.writelines(f'{x:016x}\n' for x in reps)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deletions')
    run(parser.parse_args().deletions)
