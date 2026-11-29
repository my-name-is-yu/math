"""Refactor an exact residual tensor with independent input factors over F2.

Retained terms keep all three factors. The local span enumerator returns a
decomposition, a complete exclusion, or a leaf limit. This makes no claim
about other residuals or changing the output coefficients of retained terms.
"""

import argparse
from functools import cache, reduce
from operator import xor
from pathlib import Path
import subprocess

from crt_seed import bits, span_coefficients
from verify import coefficient_errors, read_terms
from verify_extensions import bit_vector
from verify_rank7 import require
from verify_rank7_flats import echelon


def factors(path):
    n, terms = read_terms(path)
    require(n==7 and not coefficient_errors(n,terms), "invalid seven-term convolution")
    return [tuple(map(bit_vector,t)) for t in terms]


def coordinates(values):
    pivots, basis, coords = {}, [], []
    for x in values:
        c = 0
        while x:
            lead = x.bit_length()
            if lead not in pivots:
                pivots[lead] = x, 1 << len(basis)
                basis.append(x)
            row, label = pivots[lead]
            x ^= row
            c ^= label
        coords.append(c)
    return basis,coords


def expand(mask,basis):
    return reduce(xor,(v for j,v in enumerate(basis) if mask>>j&1),0)


def matrix(u,v,width):
    return sum(v << (width*j) for j in range(u.bit_length()) if u>>j&1)


@cache
def pool(a,b):
    return tuple(matrix(u,v,b) for u in range(1,1<<a) for v in range(1,1<<b))


def instance(terms):
    coordinates_by_mode = [coordinates(t[m] for t in terms) for m in range(3)]
    choices = []
    for m in range(3):
        n,h = (m+1)%3,(m+2)%3
        (bx,x),(by,y),(bz,z) = [coordinates_by_mode[i] for i in (m,n,h)]
        if len(by)*len(bz)>64:
            continue
        matrices = [matrix(v,w,len(bz)) for v,w in zip(y,z)]
        targets = [reduce(xor,(p for u,p in zip(x,matrices) if u>>j&1),0) for j in range(len(bx))]
        d = len(echelon(targets))
        choices.append(((-d,(2**len(by)-1)*(2**len(bz)-1),m),targets,(bx,by,bz)))
    order,targets,bases = min(choices,key=lambda candidate:candidate[0])
    return order[2],targets,bases


def line(label,targets,bases,budget,limit=0):
    points = pool(len(bases[1]),len(bases[2]))
    return ' '.join(map(str,(label,len(targets),len(points),budget,limit,*targets,*points)))


def recover(mode,targets,bases,indices):
    bx,by,bz = bases
    candidates = pool(len(by),len(bz))
    rows,_,used = span_coefficients([candidates[i] for i in indices],targets)
    result = []
    for j in used:
        a,b = divmod(indices[j],(1<<len(bz))-1)
        output = sum(((v>>j)&1)<<k for k,v in enumerate(rows))
        t = [0,0,0]
        t[mode] = expand(output,bx)
        t[(mode+1)%3] = expand(a+1,by)
        t[(mode+2)%3] = expand(b+1,bz)
        result.append(tuple(t))
    return result


def packed_tensor(terms):
    return reduce(xor,(sum(w << (13*(7*i+j)) for i in range(7) for j in range(7)
                           if (u>>i)&(v>>j)&1) for u,v,w in terms),0)


def refactor(binary,terms,budget,limit=0):
    mode,targets,bases = instance(terms)
    if len(echelon(targets))>budget:
        return "FLATTENING",None
    if not any(targets):
        return "FOUND",[]
    request = line(0,targets,bases,budget,limit)
    output = subprocess.check_output([binary],input=request+'\n',text=True).split()
    require(output[0]=="0" and output[1] in ("FOUND","EXCLUDED","LIMIT"), "invalid span result")
    if output[1]!="FOUND":
        return output[1],None
    indices = list(map(int,output[output.index("indices")+1:]))
    replacement = recover(mode,targets,bases,indices)
    require(len(replacement)<=budget and packed_tensor(terms)==packed_tensor(replacement),
            "incorrect recovered residual")
    return "FOUND",replacement


def encoded(terms):
    return [(bits(u,7),bits(v,7),bits(w,13)) for u,v,w in terms]


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("span_checker")
    p.add_argument("scheme")
    p.add_argument("slots",nargs="+",type=int,help="one-based slot indices")
    p.add_argument("--budget",type=int)
    p.add_argument("--limit",type=int,default=0,help="leaf cap, zero for exhaustive")
    p.add_argument("--output",type=Path)
    args = p.parse_args()
    terms = factors(args.scheme)
    keep = {i-1 for i in args.slots}
    require(len(keep)==len(args.slots) and all(0<=i<len(terms) for i in keep), "invalid slot list")
    residual = [t for i,t in enumerate(terms) if i in keep]
    budget = len(residual)-1 if args.budget is None else args.budget
    status,new = refactor(args.span_checker,residual,budget,args.limit)
    print(status)
    if new is not None:
        rows = encoded([t for i,t in enumerate(terms) if i not in keep]+new)
        require(not coefficient_errors(7,rows), "full coefficient check failed")
        table = [f"7 {len(rows)}", *(' '.join(row) for row in rows)]
        if args.output:
            args.output.write_text('\n'.join(table)+'\n')
        else:
            print(*table,sep='\n')
