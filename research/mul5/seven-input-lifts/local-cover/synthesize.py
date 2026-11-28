#!/usr/bin/env python3
"""Construct an optimal affine-product circuit for three seven-input shadows.

Inputs are the three nonnegative 21-bit words in lexicographic pair order.
The emitted circuit is checked on all 128 inputs. Optimality uses the theorem
and its exhaustive cover. This program does not enumerate unrestricted gates.
"""
from collections import defaultdict, deque
from functools import cache
from itertools import combinations
import gzip
import json
import sys

from verify_cover import records, shifts
from verify_lifts import BASE, HERE, MONOMIALS, PAIRS, PLANES, X, blade, polar, select, sums
from verify_slices import action, wedge


def distinct_basis(words):
    chosen = []
    space = {0}
    for w in words:
        if w not in space:
            chosen.append(w)
            space |= {s ^ w for s in space}
    return chosen


def decompose(q):
    """Split an alternating form into half-rank many blades."""
    factors = []
    while q:
        i,j = PAIRS[(q & -q).bit_length()-1]
        a,b = polar(q,1<<i),polar(q,1<<j)
        factors.append((a,b))
        q ^= blade(a,b)
    return factors


def at_most_five(target):
    """Find a shortest flat circuit on a three-space if it has cost at most five."""
    words = sums(target)
    bucket = defaultdict(list)
    for d in PLANES:
        bucket[min(d^t for t in words)].append(d)
    inside = bucket.pop(0,[])
    labels = sorted(bucket)

    def try_cosets(gates, required):
        if len(gates) >= required:
            basis = distinct_basis(gates)
            if len(basis) == required and set(target) <= set(sums(basis)):
                return [PLANES[q] for q in basis]
        return None

    if (g := try_cosets(inside,3)) is not None:
        return g
    for x in labels:
        if (g := try_cosets(inside+bucket[x],4)) is not None:
            return g
    # If the three buckets and the internal blades have fewer than five
    # members altogether, the five-dimensional ambient cannot be generated.
    # With <=1 internal blade, at least one nonzero bucket must be repeated.
    active = labels if len(inside) >= 2 else [x for x in labels if len(bucket[x]) >= 2]
    active_set = set(active)
    for x in active:
        for y in labels:
            if y == x or (y < x and y in active_set):
                continue
            xy = bucket.get(x^y,())
            if len(inside)+len(bucket[x])+len(bucket[y])+len(xy) < 5:
                continue
            if (g := try_cosets([*inside,*bucket[x],*bucket[y],*xy],5)) is not None:
                return g
    return None


def smaller_output(target):
    if not target:
        return []
    if len(target) == 1:
        return decompose(target[0])
    # The three column types for a pair give three sums of blades. In any
    # representation of size <=5 one of those sums has blade-cost <=1.
    # GL(2,2) can place this sum in the shared column.
    p,q = target
    best = decompose(p)+decompose(q)
    if len(best) <= 1:
        return best
    words = [p,q,p^q]
    # Distances to zero or a single blade also determine scalar rank <=4 by
    # symplectic elimination. Cache only scalar costs during this search.
    @cache
    def scalar(z):
        r = 0
        while z:
            i,j = PAIRS[(z&-z).bit_length()-1]
            z ^= blade(polar(z,1<<i),polar(z,1<<j))
            r += 1
        return r
    for a,b in combinations(words,2):
        for shared in (0,*PLANES):
            cost = int(bool(shared))+scalar(a^shared)+scalar(b^shared)
            if cost < len(best):
                best = decompose(shared)+decompose(a^shared)+decompose(b^shared)
    return best


def compose(columns, after):
    points = sums(columns)
    return tuple(points[v] for v in after)


def section(forms):
    for n in [64,*range(1,64),*range(65,128)]:
        pivot = n & -n
        cols = [e | (pivot if (e&n) else 0) for i in range(7) if (e:=1<<i) != pivot]
        restricted = tuple(sum(((polar(q,a)&b).bit_count()%2)<<j
                               for j,(a,b) in enumerate(combinations(cols,2))) for q in forms)
        if len(set(sums(restricted))) == 8:
            return restricted,cols,pivot
    raise AssertionError('independent section missing')


def normalize(forms):
    restricted,section_cols,transverse = section(forms)
    data = json.loads(gzip.decompress((HERE/'six-input-cover.json.gz').read_bytes()))
    flags = {tuple(row['prefix']):row for row in data['flags']}
    prefix = ()
    tail = restricted
    inputs = tuple(1<<i for i in range(6))
    while tail:
        row = flags[prefix]
        sub = sums(prefix)
        def label(w):
            return min(w^t for t in sub)
        first = label(tail[0])
        reps = set(row['representatives'])
        todo = deque([first])
        path = {first:None}
        generators = [(tuple(c),action(tuple(c))) for c in row['maps']]
        while todo:
            word = todo.popleft()
            if word in reps:
                break
            for j,(_,g) in enumerate(generators):
                v = label(g(word))
                if v not in path:
                    path[v] = (word,j)
                    todo.append(v)
        else:
            raise AssertionError('unrepresented section flag')
        prefix += (word,)
        chain = []
        while word != first:
            word,j = path[word]
            chain.append(j)
        tail = tail[1:]
        for j in reversed(chain):
            cols,g = generators[j]
            inputs = compose(inputs,cols)
            tail = tuple(g(w) for w in tail)
    change = next(row for row in data['changes'] if tuple(row['flag']) == prefix)
    base = tuple(change['target'])
    inputs = compose(inputs,change['inputs'])
    normal_forms = sums([action(inputs)(q) for q in restricted])
    readout = [normal_forms.index(q) for q in base]
    cols = compose(section_cols,inputs)
    slope_rows = [sum(((polar(q,transverse)&c).bit_count()%2)<<j for j,c in enumerate(cols)) for q in forms]
    slope = sum(select(m,slope_rows) << (6*i) for i,m in enumerate(readout))
    translations = shifts(base)
    canonical = min(slope^s for s in translations)
    shear = translations.index(slope^canonical)
    return (base,canonical), (*cols,transverse^select(shear,cols))


def combination(rows, word):
    pivots = {}
    for j,v in enumerate(rows):
        c = 1<<j
        while v:
            pivot = v.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = v,c
                break
            w,d = pivots[pivot]
            v,c = v^w,c^d
    coeff = 0
    while word:
        item = pivots.get(word.bit_length()-1)
        if item is None:
            return None
        w,d = item
        word,coeff = word^w,coeff^d
    return coeff


def from_basis(base,slope,ds,factors):
    words = sums(ds)
    masks = [words.index(q) for q in base]
    def pack(c,v):
        return sum(v<<(6*i) for i in range(3) if c>>i&1)
    gates = [factors[d] for d in ds]
    toggles = []
    for j,(a,b) in enumerate(gates):
        col = sum(((m>>j)&1)<<i for i,m in enumerate(masks))
        toggles.extend([pack(col,b),pack(col,a)])
    extra = 6-len(ds)
    for columns in combinations(range(1,8),extra):
        if len(set(sums(columns))) != 1<<extra:
            continue
        variables = toggles + [pack(c,1<<i) for c in columns for i in range(6)]
        choice = combination(variables,slope)
        if choice is None:
            continue
        out = []
        for a,b in gates:
            out.append((a|((choice&1)<<6), b|(((choice>>1)&1)<<6)))
            choice >>= 2
        for _ in columns:
            if choice & 63:
                out.append((64,choice&63))
            choice >>= 6
        return out
    return None


def long_circuit(forms):
    route,cols = normalize(forms)
    changes = {(tuple(r[:3]),r[3]):r for r in records('chart-changes.jsonl.gz')}
    if route in changes:
        row = changes[route]
        route = tuple(row[4:7]),row[7]
        cols = compose(cols,row[8:15])
    base,slope = route
    if base == BASE:
        for name in ('upper.jsonl','exceptions.jsonl'):
            for line in (HERE/name).read_text().splitlines():
                r = json.loads(line)
                if r['slope'] == slope:
                    gates = r.get('quadratic',r)['gates']
                    break
            else:
                continue
            break
        else:
            raise AssertionError('constant-rank chart missing')
    else:
        cheap = {tuple(r['forms']):r['bases'] for r in records('lift-bases.jsonl.gz')}
        if base in cheap:
            bases = cheap[base]
        else:
            bases = next(r['bases'] for l in (HERE/'other-bases.jsonl').read_text().splitlines()
                         if tuple((r:=json.loads(l))['base']) == base)
        factors = {wedge(a,b):(a,b) for a,b in combinations(range(1,64),2) if b < (a^b)}
        for ds in bases:
            gates = from_basis(base,slope,ds,factors)
            if gates is not None:
                break
        else:
            raise AssertionError('constructive cover missing')
    points = sums(cols)
    inverse = [points.index(1<<j) for j in range(7)]
    def pull(l):
        return sum(((l&col).bit_count()%2)<<i for i,col in enumerate(inverse))
    return [(pull(a),pull(b)) for a,b in gates]


def synthesize(forms):
    if len(forms) != 3 or not all(isinstance(q,int) and 0 <= q < 1<<21 for q in forms):
        raise ValueError('Supply three 21-bit quadratic coefficient words')
    basis = distinct_basis(forms)
    if len(basis) < 3:
        gates = smaller_output(basis)
    else:
        gates = at_most_five(forms)
        if gates is None:
            gates = long_circuit(forms)
    shadows = sums([blade(a,b) for a,b in gates])
    functions = [select(a,X) & select(b,X) for a,b in gates]
    outputs = []
    for q in forms:
        m = shadows.index(q)
        affine = select(m,[a&b for a,b in gates])
        output = (m<<7) | affine
        assert select(output,[*X,*functions]) == select(q,MONOMIALS)
        outputs.append(output)
    return {'forms':forms,'gates':gates,'outputs':outputs}


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('Usage: python3 -B synthesize.py FORM0 FORM1 FORM2')
    print(json.dumps(synthesize([int(v,0) for v in sys.argv[1:]]),separators=(',',':')))
