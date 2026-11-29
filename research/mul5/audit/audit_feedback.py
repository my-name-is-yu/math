"""Check P* absorption arithmetic and orbit covariance independently.

This covers the enlarged state after the quadratic return. It does not check
other birth orders, fixed-space closure, or an unrestricted circuit bound.
"""
from itertools import product, combinations
from collections import deque, Counter
from time import perf_counter


def parity(n):
    return n.bit_count() & 1


def table(inputs):
    return sum(parity(a & inputs) << a for a in range(1024))


def span(rows):
    result = [0]
    for r in rows:
        result += [v ^ r for v in result]
    return result


def basis(rows, base=()):
    # Store the reduced vectors keyed by the *lowest* pivot instead of the
    # in-tree reduction convention. Rebuild a spanning basis without tags.
    out = dict(base)
    for v in rows:
        while v:
            pivot = v & -v
            if pivot not in out:
                out[pivot] = v
                break
            v ^= out[pivot]
    return tuple(sorted(out.items()))


def residual(v, base):
    for pivot, row in base:
        if v & pivot:
            v ^= row
    return v


def permute(f, mapping):
    return sum(((f >> image) & 1) << pt for pt, image in enumerate(mapping))


def carryless(a, b):
    result = 0
    for i in range(5):
        if b >> i & 1:
            result ^= a << i
    return result


ONE = (1 << 1024) - 1
V = [table(1 << j) for j in range(10)]
L = span(V)
A = [ONE, *V]
T = [sum(((carryless(x & 31, x >> 5) >> j) & 1) << x for x in range(1024)) for j in range(9)]
R = list(T[i] for i in (0, 8))
R.insert(1, sum(parity(carryless(x & 31, x >> 5)) << x for x in range(1024)))
r_forms = (1,31,16)
residues = (13,22,27)
D = [L[r] & L[r << 5] for r in residues]
C = [*A, *R, *D]
C_basis = basis(C)
T_basis = basis([*A, *T])
assert len(C_basis) == 17 and len(T_basis) == 20
assert len(basis(T, C_basis)) - len(C_basis) == 4
for d, e in combinations(D, 2):
    assert residual(d ^ e, T_basis) == 0
assert residual(D[0], T_basis)


def dcoeff(r, side):
    return r if side == 0 else r << 5 if side == 1 else r | (r << 5)


def mobius(v):
    for i in range(10):
        v ^= (v & (ONE ^ V[i])) << (1 << i)
    return v


def feedback_audit():
    allowed = {}
    for code, y in enumerate(span([*V, *R])):
        for y0 in (y, ONE ^ y):
            if y0 in (0, ONE):
                continue
            points = ONE ^ y0
            # Use direct restriction to the zero set, with independent pivots.
            if residual(D[0] & points, basis(t & points for t in [*A,*T])) == 0:
                allowed[(code, y0 != y)] = y0
    assert set(allowed) == {(dcoeff(r, s), c) for r, s, c in product(residues, range(3), range(2))}
    print("18 independently checked affine absorption factors", flush=True)

    count = 0
    charts = 0
    # Certify the top-degree argument in coordinates: every independent
    # rational colour pair has a nonzero degree-4 component, and its
    # product with each allowable affine y has nonzero degree five.
    quartics = 0
    for u,v in combinations(span(R)[1:], 2):
        quartic = mobius(u & v)
        assert any((quartic >> i) & 1 for i in range(1024) if i.bit_count() == 4)
        for y in allowed.values():
            top = mobius(u & v & y)
            assert any((top >> i)&1 for i in range(1024) if i.bit_count() == 5)
            quartics += 1
    print(f"{quartics} independent-colour quartic products retain degree five", flush=True)
    high = sum(1<<i for i in range(1024) if i.bit_count() >= 3)
    quarter = sum(1<<i for i in range(1024) if i.bit_count() >= 4)
    for (y_form, _), y in allowed.items():
        y_residue = L[y_form]
        attainable_q = basis([*(y & t for t in [*A, *R])], T_basis)
        scope = basis([y_residue & t for t in V], C_basis)
        # A nonconstant y is an affine divisor.  Check in this branch that
        # all z in the P* coset it absorbs are already in the granted state.
        z_count = 0
        for tz in span([*A,*T]):
            z = tz ^ D[0]
            if z & y == z:
                assert residual(z, C_basis) == 0
                z_count += 1
        assert z_count
        for r in span(R)[1:]:
            gy = y_residue & r
            for ell in L:
                g = ell & r
                if not mobius(g) & high or mobius(y & g) & quarter:
                    continue
                charts += 1
                difference = residual(g ^ gy, scope)
                goal = residual((y & g) ^ D[0], attainable_q)
                E = span([residual(y & ell & v, attainable_q) for v in V])
                H = span([residual(ell & v, scope) for v in V])
                for a, b in zip(E,H):
                    if a == goal:
                        count += 1
                        assert difference == b
    assert (charts, count) == (288, 130320)
    print("288 charts, 130320 feasible tuples; all have a pure factor representative", flush=True)


def quotient(r, c, m):
    absorb = [r, r<<5]
    absorb += [rf << side for j, rf in enumerate(r_forms) if c >> j & 1 for side in (0, 5)]
    assert len(basis(absorb)) == len(absorb)
    return residual(m, basis(absorb))


def xform_input(pt, action):
    a, b = pt & 31, pt >> 5
    def reverse(s):
        return sum((s >> i & 1) << (4-i) for i in range(5))
    def translate(s):
        powers = [1,3,5,15,17] # (t+1)^i in GF(2)[t]
        vals = 0
        for v,support in enumerate(powers):
            if s >> v & 1:
                vals ^= support
        return vals
    if action == 0:
        return reverse(a) | (reverse(b)<<5)
    if action == 1:
        return translate(a) | (translate(b)<<5)
    if action == 2:
        return b | (a<<5)
    return (a^b) | (b<<5)


def output_case(case):
    r, s, c, m = case
    l_form = dcoeff(r,s)
    q = L[l_form]
    colour = 0
    for i,v in enumerate(R):
        if c >> i & 1:
            colour ^= v
    g = q & (colour ^ L[m])
    other = L[ dcoeff(r, 1 if s == 0 else 0) ]
    h = q & (colour ^ L[m] ^ other)
    d = L[r] & L[r << 5]
    assert residual(g ^ h ^ d, basis(A)) == 0
    return g


def orbit_audit():
    cases = {(r,s,c,quotient(r,c,m)) for r,s,c,m in product(residues, range(3), range(1,8), range(1024))}
    assert len(cases) == 2196
    action_maps = [[xform_input(pt, act) for pt in range(1024)] for act in range(4)]
    all_cases = {}
    by_shadow = {}
    for case in cases:
        g = output_case(case)
        all_cases[case] = g
        high = mobius(g) & sum(1 << j for j in range(1024) if j.bit_count() >= 3)
        r,s,c,m = case
        assert high
        assert by_shadow.setdefault(high, (r,s,c)) == (r,s,c)
    assert len(by_shadow) == 63
    # Check zero-correction shifts semantically on every generator and
    # verify that gauge moves preserve the *granted* start and end states.
    transports = []
    for r,s,c in by_shadow.values():
        base = output_case((r,s,c,0))
        for v in (r, r<<5):
            assert residual(output_case((r,s,c,v)) ^ base,C_basis) == 0
        for j,rf in enumerate(r_forms):
            if c>>j & 1:
                for turn in (0,5):
                    v = rf << turn
                    shift = next(h for h in range(1024) if
                                 all(((parity(h & (w << t))) ==
                                      (int(w==rf and t!=turn))) for
                                      w,t in product(r_forms,(0,5)))
                                 and all(not parity(h & (res << t))
                                         for res,t in product(residues,(0,5))))
                    transported = permute(base, [x ^ shift for x in range(1024)])
                    assert residual(transported ^ output_case((r,s,c,v)), C_basis)==0
                    assert all(residual(permute(t, [x ^ shift for x in range(1024)]), T_basis)==0 for t in T)
    tb = basis([*A,*T,D[0]])
    for mymap in action_maps:
        assert len(set(mymap)) == 1024
        assert all(residual(permute(f, mymap), C_basis)==0 for f in C)
        assert all(residual(permute(f, mymap), T_basis)==0 for f in [*A,*T])
        assert all(residual(permute(f, mymap), tb)==0 for f in [*A,*T,D[0]])
        edges = {}
        # Compute a correction mask by substitution of its 10 truth values at
        # unit vectors; images of the rational colour are read semantically.
        linears = [sum(parity(mymap[1<<j] & (1<<i)) << j for j in range(10)) for i in range(10)]
        Lmap = span(linears)
        for case,g in all_cases.items():
            r,s,c,m = case
            pure = permute(output_case((r,s,c,0)),mymap)
            high = mobius(pure) & sum(1<<i for i in range(1024) if i.bit_count()>=3)
            u,v,w = by_shadow[high]
            # There is a unique m modulo the multiplication kernel after
            # subtracting any low-degree discrepancy in the pure colour.
            target = output_case((u,v,w,0))
            alt = residual(pure^target, C_basis)
            delta = next(k for k in range(1024) if
                         residual(output_case((u,v,w,k)) ^ target, C_basis) == alt)
            dest = (u,v,w,quotient(u,w,Lmap[m]^delta))
            assert dest in all_cases
            raw = (u,v,w,Lmap[m]^delta)
            pulled = permute(g,mymap)
            assert residual(pulled ^ output_case(raw), C_basis)==0
            assert quotient(u,w,Lmap[m]^delta) == dest[3]
            edges[case] = dest
        assert len(set(edges.values())) == 2196
        transports.append(edges)
    todo = set(cases)
    classes = []
    while todo:
        root = min(todo)
        seen, pending = {root}, deque([root])
        while pending:
            cur = pending.popleft()
            for edges in transports:
                cand = edges[cur]
                if cand not in seen:
                    pending.append(cand)
                    seen.add(cand)
        todo.difference_update(seen)
        classes.append(len(seen))
    assert len(classes)==83
    print("2196 classes, 8784 independently checked substitution edges, 83 orbits", flush=True)


if __name__ == "__main__":
    start = perf_counter()
    feedback_audit()
    orbit_audit()
    print(f"{perf_counter()-start:.3f}s")
