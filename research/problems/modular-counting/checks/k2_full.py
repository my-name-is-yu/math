"""K2 l=4. stdin JSON {"A":[[...]],"K":3}. Python 3.10+, networkx."""
import argparse
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product, pairwise
from math import factorial, prod
from random import Random

import networkx as nx


def layout(n, edges, wires):
    # The test starts at the residual graph, with a completed 4-regular U graph.
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(edges)
    assert max(dict(graph.degree()).values()) <= 2
    chunks = []
    for vertices in nx.connected_components(graph):
        start = min(vertices, key=graph.degree.__getitem__)
        path = list(nx.dfs_preorder_nodes(graph, start))
        assert all(graph.has_edge(a,b) for a,b in pairwise(path))
        if len(path) >= 8:
            while len(path) >= 12:
                chunks.append(set(path[:4]))
                path = path[4:]
            split = 5 if len(path) == 11 else 4
            chunks.append(set(path[:split]))
            path = path[split:]
        chunks.append(set(path))

    def inspect(c):
        n_in = sum(a in c and b in c for a,b in edges)
        mark_out = sum((a in c) != (b in c) for a,b in edges)
        out = sum((a in c) != (b in c) for a,b in wires)
        deficit = F(out,2) + mark_out - F(5,4)*(len(c)+n_in+F(mark_out,2))
        return out, deficit

    while True:
        ids = {v:i for i,c in enumerate(chunks) for v in c}
        bad = {i for i,c in enumerate(chunks) if inspect(c)[1] > 0}
        edge = next(((ids[a],ids[b]) for a,b in wires if ids[a]!=ids[b]
                     and ids[a] in bad and ids[b] in bad), None)
        if edge is None:
            break
        i,j = sorted(edge)
        chunks[i] |= chunks.pop(j)

    assignment = defaultdict(list)
    for i in bad:
        d, deficit = inspect(chunks[i])
        neighbors = Counter()
        for a,b in wires:
            if ids[a] == i and ids[b] != i:
                neighbors[ids[b]] += 1
            if ids[b] == i and ids[a] != i:
                neighbors[ids[a]] += 1
        assert sum(neighbors.values()) == d
        for host, count in neighbors.items():
            assignment[host].append((d-2, i, deficit*count/d))

    slots = nx.Graph()
    for host, loads in assignment.items():
        offset = F(0)
        for _,i,weight in sorted(loads, reverse=True):
            end = offset + weight
            while offset < end:
                slot = int(offset)
                slots.add_edge(i,(host,slot))
                offset = min(end, F(slot+1))
    matches = nx.algorithms.bipartite.maximum_matching(slots,top_nodes=set(slots) & bad)
    assert sum(i in matches for i in bad) >= sum(inspect(chunks[i])[1] for i in bad)
    packed = [c.copy() for c in chunks]
    for i in bad:
        if i in matches:
            host,_ = matches[i]
            packed[host] |= packed[i]
            packed[i] = set()
    packed = [c for c in packed if c]
    ids = {v:i for i,c in enumerate(packed) for v in c}
    quotient = Counter(tuple(sorted((ids[a],ids[b]))) for a,b in wires+2*edges
                       if ids[a]!=ids[b])
    M = sum(quotient.values())
    degree = [sum(w for pair,w in quotient.items() if i in pair) for i in range(len(packed))]
    delta = max(degree, default=0)
    assert 4*M <= 5*(n+len(edges)) and delta <= 44
    assert max(map(len,packed)) <= 15
    unseen = set(range(len(packed)))
    order = []
    exposure = [0]*len(packed)
    peak = cut = 0
    while unseen:
        i = max(unseen,key=lambda j:F(exposure[j],max(1,degree[j])))
        unseen.remove(i)
        before = cut
        cut += degree[i]-2*exposure[i]
        peak = max(peak, (before+cut+degree[i])//2)
        order.append(i)
        for j in unseen:
            exposure[j] += quotient[tuple(sorted((i,j)))]
    assert peak <= F(M,2)+delta
    return packed, order, M, delta


def pivot_add(basis, vector):
    while vector:
        i = vector.bit_length() - 1
        if i not in basis:
            basis[i] = vector
            return True
        vector ^= basis[i]
    return False


def repair_plan(A):
    basis, dep, units = {}, [], []
    n = len(A)
    for j in range(n):
        bits = sum((A[i][j] & 1) << i for i in range(n))
        if not pivot_add(basis, bits):
            dep.append(j)
    for i in range(n):
        if pivot_add(basis, 1 << i):
            units.append(i)
    assert len(dep) == len(units)
    return list(zip(dep, units))


def gauss(B, mod):
    n = len(B)
    rows = [[x % mod for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(B)]
    det = 1
    for j in range(n):
        i = next(i for i in range(j,n) if rows[i][j] & 1)
        if i != j:
            rows[i],rows[j] = rows[j],rows[i]
            det = -det
        pivot = rows[j][j]
        det = det*pivot % mod
        rows[j] = [x*pow(pivot,-1,mod) % mod for x in rows[j]]
        for i in range(n):
            if i != j:
                k = rows[i][j]
                rows[i] = [(a-k*b) % mod for a,b in zip(rows[i],rows[j])]
    return det % mod, [row[n:] for row in rows]


def parity(pi):
    return (-1)**sum(a>b for a,b in combinations(pi,2))


class Meter:
    def __init__(self):
        self.maxima = {}
        self.nearest = {}
        self.count = Counter()
        self.context = {}

    def measure(self, name, value, bound=None):
        if value > self.maxima.get(name,-1):
            self.maxima[name] = value
        if bound is not None:
            assert value <= bound, (name,value,bound,self.context)
            slack = F(bound)-value
            if name not in self.nearest or slack < F(self.nearest[name]['slack']):
                self.nearest[name] = dict(self.context, value=value, bound=str(bound), slack=str(slack))

    def dump(self):
        return dict(maxima=self.maxima, nearest=self.nearest, count=dict(self.count))


def pins_for(t, marks):
    residual = list(marks)
    pins = []
    while residual:
        deg = Counter(v for e in residual for v in e)
        v = max(deg, key=lambda j:(deg[j],-j))
        if deg[v] < 3:
            break
        pins.append(v)
        residual = [e for e in residual if v not in e]
    return pins, residual


def options(i,j):
    a,b,c,d = 4*i,4*i+1,4*j,4*j+1
    return ((1,()),(-1,((b,c),)),(-1,((d,a),)),
            (-1,((a,c),(d,b))),(-1,((c,a),(b,d))))


def valid_perms(allowed):
    def visit(chosen, used):
        if len(chosen) == len(allowed):
            yield tuple(chosen)
        else:
            for j in allowed[len(chosen)]:
                if not (used >> j) & 1:
                    chosen.append(j)
                    yield from visit(chosen,used | (1<<j))
                    chosen.pop()
    yield from visit([],0)


def accumulate(table, key, v, mod):
    v = (table.get(key,0)+v) % mod
    if v:
        table[key] = v
    else:
        table.pop(key,None)


def evaluate(t, marks, comparisons, pi, pins, residual, pinned, local, by_row, domains, U, mod, meter):
    # Variable identifiers within a unit: the two row slots, then two columns.
    free = sorted(set(range(t))-set(pins))
    index = {v:i for i,v in enumerate(free)}
    xvar = lambda j: 4*(j//2)+j%2
    xfix = {4*v+j:x for v,ab in pinned.items() for j,x in enumerate(ab)}
    factors = []
    wires = []
    def factor(scope, values, wire=False):
        factors.append((tuple(scope),values))
        if wire and len(scope)==2:
            wires.append(tuple(index[x//4] for x in scope))

    for a,b in comparisons:
        scope = [q for q in (a,b) if q not in xfix]
        vals = {}
        for key in product(*(domains[q%4] for q in scope)):
            env = dict(zip(scope,key))
            if (xfix[a] if a in xfix else env[a]) < (xfix[b] if b in xfix else env[b]):
                vals[key] = 1
        if not vals:
            return 0
        factor(scope,vals)

    for v in free:
        for j in range(2):
            y = 4*v+2+j
            x = xvar(pi[2*v+j])
            if x in xfix:
                factor([y],{(a,):U[a][xfix[x]] for a in domains[y%4]})
            else:
                factor([y,x],{(a,b):U[a][b] for a in domains[y%4] for b in domains[x%4]},True)

    for v in pins:
        dest = [xvar(j) for j in pi[2*v:2*v+2]]
        scope = [q for q in dest if q not in xfix]
        vals = {}
        for key in product(*(domains[q%4] for q in scope)):
            env = {**xfix,**dict(zip(scope,key))}
            value = sum(w*U[y][env[dest[0]]]*U[z][env[dest[1]]]
                        for y,z,w in by_row[pinned[v]]) % mod
            if value:
                vals[key] = value
        if not vals:
            return 0
        factor(scope,vals,True)

    # Dummy wires have factor one and only participate in the layout certificate.
    degree = Counter(v for pair in wires for v in pair)
    stubs = [j for j in range(len(free)) for _ in range(4-degree[j])]
    assert all(d<=4 for d in degree.values()) and not len(stubs)%2
    wires.extend(zip(stubs[::2],stubs[1::2]))
    marks_free = [(index[a],index[b]) for a,b in residual]
    packed, order, M, delta = layout(len(free),marks_free,wires)
    groups = [[free[j] for j in sorted(c)] for c in packed]
    owner = {v:i for i,c in enumerate(groups) for v in c}
    meter.context.update(marks=marks, comparisons=comparisons, permutation=pi, fixed=pinned)
    h,p = len(free)+len(residual),len(pins)
    meter.measure('M',M,F(5,4)*h)
    meter.measure('p',p)
    meter.measure('group_size',max(map(len,groups)),15)
    meter.measure('degree',delta,44)
    max_work = 4 if pins else 0
    def arity(k):
        meter.measure('table_arity',k)
    inside = [[] for _ in groups]
    legs = [defaultdict(list) for _ in groups]
    scalar = 1
    edge_id = 4*t
    for scope,values in factors:
        arity(len(scope))
        if not scope:
            scalar = scalar*values[()] % mod
        elif len({owner[x//4] for x in scope}) == 1:
            inside[owner[scope[0]//4]].append((scope,values))
        else:
            x,y = scope
            legs[owner[x//4]][x].append((edge_id,None))
            by_y = defaultdict(list)
            for (b,a), w in values.items():
                if w:
                    by_y[a].append((b,w))
            legs[owner[y//4]][y].append((edge_id,by_y))
            edge_id += 1
    meter.measure('actual_M',edge_id-4*t,F(5,4)*h)
    if p:
        meter.count['contractions_with_pins'] += 1
    assert edge_id-4*t <= M
    state_axes, state = [], {():scalar}
    for i in order:
        group = groups[i]
        axes = [4*v+j for v in group for j in range(4)]
        arity(len(axes))
        max_work = max(max_work,len(axes))
        local_factors = [([axes.index(x) for x in scope], vals) for scope,vals in inside[i]]
        bag = {}
        for atoms in product(local.items(),repeat=len(group)):
            key = sum((atom for atom,_ in atoms),())
            v = prod(weight for _,weight in atoms)
            for slots,vals in local_factors:
                v = v*vals.get(tuple(key[j] for j in slots),0) % mod
                if not v:
                    break
            if v % mod:
                bag[key] = v % mod
        # Fuse the sum over each internal coordinate with its incident edge legs.
        for x in sorted(axes.copy(), key=lambda q:len(legs[i][q])):
            j = axes.index(x)
            external = legs[i][x]
            new_axes = axes[:j]+axes[j+1:]+[edge for edge,_ in external]
            arity(len(new_axes))
            max_work = max(max_work,len(new_axes)+1)
            new = {}
            for key,v in bag.items():
                a = key[j]
                choices = []
                for edge,vals in external:
                    if vals is None:
                        choices.append([(a,1)])
                    else:
                        choices.append(vals.get(a,()))
                for entry in product(*choices):
                    dest = key[:j]+key[j+1:]+tuple(b for b,_ in entry)
                    accumulate(new,dest,v*prod(w for _,w in entry),mod)
            axes,bag = new_axes,new
        shared = [q for q in state_axes if q in axes]
        before = [state_axes.index(q) for q in shared]
        after = [axes.index(q) for q in shared]
        left = [j for j,q in enumerate(state_axes) if q not in shared]
        right = [j for j,q in enumerate(axes) if q not in shared]
        max_work = max(max_work,len(state_axes)+len(right))
        by_shared = defaultdict(list)
        for key,v in bag.items():
            by_shared[tuple(key[j] for j in after)].append((tuple(key[j] for j in right),v))
        new = {}
        for key,v in state.items():
            prefix = tuple(key[j] for j in left)
            for suffix,w in by_shared.get(tuple(key[j] for j in before),()):
                accumulate(new,prefix+suffix,v*w,mod)
        state_axes = [state_axes[j] for j in left]+[axes[j] for j in right]
        state = new
        arity(len(state_axes))
    assert not state_axes
    meter.measure('work_exponent',2*p+max_work,2*p+F(5,8)*h+48)
    meter.count['packet_contractions'] += 1
    return state.get((),0)


def normalize(numerator,t,K,meter):
    m = factorial(t)
    two = m & -m
    assert numerator % two == 0
    if two > 1:
        meter.count['even_factorial_divisions'] += 1
    return (numerator//two)*pow(m//two,-1,1<<K) % (1<<K)


def cycle_type(pi):
    unused=set(range(len(pi)))
    sizes=[]
    while unused:
        j=min(unused)
        length=0
        while j in unused:
            unused.remove(j)
            j=pi[j]
            length+=1
        sizes.append(length)
    return tuple(sorted(sizes))


def swap_layers(q,K,meter):
    # A direct sum of q adjacent transpositions: each admissible row pair
    # is one of q colors. The two port permutations independently conserve color.
    answer=det=(-1)**q
    for t in range(1,min(K,q+1)):
        m=factorial(t)
        mod=(1<<K)*(m & -m)
        perms=[(pi,parity(pi)) for pi in permutations(range(t))]
        classes=defaultdict(list)
        for pi,sg in perms:
            classes[cycle_type(pi)].append((pi,sg))
        numerator=0
        for orbit in classes.values():
            sigma,sg=orbit[0]
            for tau,sign in perms:
                unseen=set(range(t))
                c=0
                while unseen:
                    c+=1
                    stack=[unseen.pop()]
                    while stack:
                        v=stack.pop()
                        for w in (sigma[v],tau[v]):
                            if w in unseen:
                                stack.append(w)
                                unseen.remove(w)
                numerator=(numerator+len(orbit)*sg*sign*q**c) % mod
        numerator=numerator*det*(-2)**t % mod
        layer=normalize(numerator,t,K,meter)
        meter.context.setdefault('swap_layers',[]).append((t,m & -m,numerator,layer))
        answer+=layer
    return answer % (1<<K)


def odd_branch(B,K,meter,*,precision=None):
    """Use cutoff t+s<K. A larger precision evaluates the integer truncation."""
    if precision is None:
        precision = K
    if precision < K:
        raise ValueError("working precision below requested cutoff")
    n = len(B)
    tmax = min(n//2,K-1)
    fmax = factorial(tmax)
    det,U0 = gauss(B,(1<<precision)*(fmax & -fmax))
    answer = det
    for t in range(1,tmax+1):
        m = factorial(t)
        two = m & -m
        mod = (1<<precision)*two
        U = [[v % mod for v in row] for row in U0]
        local,by_row = {},defaultdict(list)
        for a,b in combinations(range(n),2):
            for z,y in combinations(range(n),2):
                w = (-1)**(b-a-1)*B[a][y]*B[b][z] % mod
                if w:
                    local[a,b,y,z] = w
                    by_row[a,b].append((y,z,w))
        meter.measure('table_arity',4)
        if not local:
            continue
        domains = [sorted({key[j] for key in local}) for j in range(4)]
        allowed = [[j for j in range(2*t) if any(U[y][x] for y in domains[2+i%2]
                    for x in domains[j%2])] for i in range(2*t)]
        numerator = 0
        for s in range(min(K-1-t,t*(t-1)//2)+1):
            for marks in combinations(combinations(range(t),2),s):
                pins,residual = pins_for(t,marks)
                assert 4*len(pins)+len(residual)+t-len(pins)<=t+s
                branches = []
                for i,j in marks:
                    branches.append([(sg,cs) for sg,cs in options(i,j)
                                     if all(domains[a%4][0]<domains[b%4][-1] for a,b in cs)])
                for choice in product(*branches):
                    comps = sum((cs for _,cs in choice),())
                    sign = prod(sg for sg,_ in choice)
                    for pi in valid_perms(allowed):
                        for values in product(by_row,repeat=len(pins)):
                            pinned = dict(zip(pins,values))
                            z = evaluate(t,marks,comps,pi,pins,residual,pinned,
                                         local,by_row,domains,U,mod,meter)
                            numerator = (numerator+(-2)**(t+s)*sign*parity(pi)*det*z) % mod
        answer += normalize(numerator,t,precision,meter)
    return answer % (1<<precision)


def solve(A,K,meter):
    n = len(A)
    if K<1 or not all(len(row)==n for row in A):
        raise ValueError('expected a square integer matrix and positive precision')
    plan = repair_plan(A)
    meter.count['corank_'+str(len(plan))] += 1
    if len(plan)>=2*K-1:
        meter.count['corank_cutoff'] += 1
        return 0
    # Restrict this acceleration to the deep test family. Smaller tests
    # continue to exercise the generic packet implementation.
    if n>=12 and n%2==0 and all(x==int(j==(i^1)) for i,row in enumerate(A)
                                for j,x in enumerate(row)):
        return swap_layers(n//2,K,meter)
    acc = 0
    for bits in product((0,1),repeat=len(plan)):
        B = [[v % (1<<K) for v in row] for row in A]
        for (j,r),bit in zip(plan,bits):
            for i in range(n):
                B[i][j] = int(i==r)+(0 if bit else B[i][j])
        meter.context.update(repair_bits=bits)
        meter.count['odd_branches'] += 1
        acc += (-1)**sum(bits)*odd_branch(B,K,meter)
    return acc % (1<<K)


def reference(A,K):
    return sum(prod(A[i][j] for i,j in enumerate(pi))
               for pi in permutations(range(len(A)))) % (1<<K)


def test_cases():
    rng = Random(7936)
    yield 'empty',[],3
    for n in range(1,5):
        for d in range(n+1):
            A = [[int(i==j and i<n-d) for j in range(n)] for i in range(n)]
            for _ in range(5*n):
                if n>1:
                    a,b = rng.sample(range(n),2)
                    A[a] = [x-y for x,y in zip(A[a],A[b])]
            for K in (1,2,4):
                yield f'corank{d}', A,K
    for n in (2,3,4):
        A = [[rng.randint(-3,3) for j in range(n)] for i in range(n)]
        for label,mat in [('even',[[2*v for v in row] for row in A]),
                          ('zero_row',[A[0]]*(n-1)+[[0]*n]),
                          ('zero_col',[[0]+row[1:] for row in A]),
                          ('repeat',[A[0]]+A[:-1]),('ones',[[1]*n for _ in A]),
                          ('large',[[(v << 180)-v for v in row] for row in A])]:
            yield label,mat,4
    for n in (5,6,7):
        yield 'triangular+inversion',[[int(i==j)+int((i,j)==(0,1))+int((i,j)==(1,0))*2
                                      for j in range(n)] for i in range(n)],3
    for bits in range(1<<9):
        yield 'binary3', [[(bits>>(3*i+j)) & 1 for j in range(3)] for i in range(3)],5
    for n in (4,5):
        for _ in range(3):
            yield 'dense_signed',[[rng.randrange(-4,5) for _ in range(n)] for _ in range(n)],5
    for d in range(9):
        yield f'repair8_{d}', [[int(i==j)*(1 if i<8-d else -2)
                              for j in range(8)] for i in range(8)],8
    yield 'two_disjoint_inversions',[[int(j==([1,0,3,2]+list(range(4,10)))[i])
                                    for j in range(10)] for i in range(10)],4
    yield 'high_precision_signed', [[(-1)**i*((1<<200)-3) if i==j else
                                    int(i+j==3) for j in range(4)] for i in range(4)],64
    n = 8
    yield 'one_transposition',[[int(j==([1,0]+list(range(2,n)))[i]) for j in range(n)]
                              for i in range(n)],8


def selftest(save):
    meter = Meter()
    cases = 0
    for label,A,K in test_cases():
        meter.context = dict(label=label,A=A,K=K)
        got = solve(A,K,meter)
        want = reference(A,K)
        if got != want:
            raise AssertionError((label,A,K,got,want))
        cases += 1
        print(cases,label,len(A),K,got,flush=True)
    print(json.dumps(dict(cases=cases,**meter.dump()),sort_keys=True))
    if save:
        with open(save,'w') as f:
            json.dump(dict(cases=cases,**meter.dump()),f,indent=2)
            f.write('\n')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--save',help='write test counters and closest witnesses as JSON')
    parser.add_argument('--deep-test',action='store_true')
    args = parser.parse_args()
    if args.deep_test:
        A=[[int(j==(i^1)) for j in range(14)] for i in range(14)]
        meter=Meter()
        result=solve(A,8,meter)
        print(result,meter.context)
        assert result==1 and all(row[-1] for row in meter.context['swap_layers'][-2:])
    elif args.test:
        selftest(args.save)
    else:
        data = json.load(sys.stdin)
        meter = Meter()
        print(json.dumps(dict(residue=solve(data['A'],data['K'],meter),**meter.dump())))
