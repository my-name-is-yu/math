"""Encode and search all left/right forms of full binary convolution.

Generated certificates prove a particular CNF; see RANK.md for its scope and
the necessary conditions used by each option. SAT output is coefficient-checked.
"""

import argparse
from itertools import combinations, product
from pathlib import Path

from crt_seed import bits, polynomial_remainder
from restriction_bounds import LOWER, griesmer
from verify import coefficient_errors


def quotient_bound(modulus):
    """Alder–Strassen, or a binary-code bound when the modulus is irreducible."""
    degree = modulus.bit_length()-1
    rest, factors = modulus, set()
    for d in range(1, degree+1):
        for g in range(1 << d, 1 << (d+1)):
            # Smaller irreducible factors have already been divided out.
            while rest.bit_length() >= g.bit_length() and not polynomial_remainder(rest, g):
                quotient = 0
                while rest.bit_length() >= g.bit_length():
                    shift = rest.bit_length()-g.bit_length()
                    rest ^= g << shift
                    quotient |= 1 << shift
                rest = quotient
                factors.add(g)
    assert rest == 1
    if modulus == 1 << 5:
        # Covanov (2019), Table 3, ShortProduct5.
        return 11
    if factors == {modulus}:
        if degree == 5:
            return 13  # A [12,5,5] binary code is impossible (verify_rank5.py).
        # A [14,6,6] code would have a [8,5,>=3] residual, contradicting Hamming.
        return 15 if degree == 6 else griesmer(degree, degree)
    return 2*degree-len(factors)


class Encoding:
    def __init__(self):
        from pysat.formula import CNF, IDPool
        self.cnf = CNF()
        self.vars = IDPool()

    def var(self):
        return self.vars.id()

    def clause(self, literals):
        if True in [lit for lit in literals if isinstance(lit, bool)]:
            return
        self.cnf.append([lit for lit in literals if not isinstance(lit, bool)])

    @staticmethod
    def neg(x):
        return not x if isinstance(x, bool) else -x

    def both(self, values):
        if any(v is False for v in values):
            return False
        items = list(set(v for v in values if v is not True))
        if not items:
            return True
        if len(items) == 1:
            return items[0]
        out = self.var()
        for item in items:
            self.cnf.append([-out, item])
        self.cnf.append([out, *(-item for item in items)])
        return out

    def either(self, values):
        return self.neg(self.both([self.neg(v) for v in values]))

    def xor(self, values):
        """Represent XOR of Boolean constants and literals."""
        parity, pending = False, set()
        for v in values:
            if isinstance(v, bool):
                parity ^= v
            else:
                parity ^= v < 0
                pending.symmetric_difference_update({abs(v)})
        if not pending:
            return parity
        first, *remaining = sorted(pending)
        for second in remaining:
            out = self.var()
            self.cnf.extend([[-first, -second, -out], [first, second, -out],
                             [-first, second, out], [first, -second, out]])
            first = out
        return -first if parity else first

    def atleast(self, values, count):
        from pysat.card import CardEnc, EncType
        count -= sum(v is True for v in values)
        literals = [v for v in values if not isinstance(v, bool)]
        if count > len(literals):
            self.cnf.append([])
        elif count > 0:
            self.cnf.extend(CardEnc.atleast(lits=literals, bound=count, vpool=self.vars,
                                           encoding=EncType.seqcounter).clauses)

    def equal_bits(self, row, value):
        return self.both([v if (value >> i) & 1 else self.neg(v) for i, v in enumerate(row)])

    def less(self, left, right):
        equal = True
        allowed = []
        for a, b in zip(left, right):
            allowed.append(self.both([equal, self.neg(a), b]))
            equal = self.both([equal, self.neg(self.xor([a, b]))])
        return self.either(allowed)

    def strict_order(self, left, right):
        self.clause([self.less(left, right)])


def constrain_min_word(enc, output, activity, word, distance, activity_mask):
    """If exactly distance products survive, their output vectors span word times the other input."""
    if activity_mask is None:
        enc.atleast(activity, distance)
        enc.atleast([enc.neg(x) for x in activity], len(activity) - distance)
    else:
        for i, x in enumerate(activity):
            enc.clause([x if (activity_mask >> i) & 1 else enc.neg(x)])
    degree = word.bit_length() - 1
    residues = [polynomial_remainder(1 << k, word) for k in range(len(output[0]))]
    for x, row in zip(activity, output):
        for j in range(degree):
            mismatch = enc.xor([y for y, residue in zip(row, residues) if (residue >> j) & 1])
            enc.clause([enc.neg(x), enc.neg(mismatch)])
        for y in row[distance + degree:]:
            enc.clause([enc.neg(x), enc.neg(y)])


def tensor_problem(n, rank, constrain, modular, first_support=None, *,
                   cross_support=False, wang=None, asym_min=0, right_n=None,
                   left_min_word=None, left_activity=None, right_min_word=None, required_products=()):
    enc = Encoding()
    m = right_n or n
    width = n+m-1
    left_places = [1, 1 << (n-1), (1 << n)-1]
    right_places = [1, 1 << (m-1), (1 << m)-1]
    u, v, w = [], [], []
    if first_support is not None:
        first = list(first_support)
        for a in left_places:
            if a not in first:
                raise ValueError("the prescribed support lacks a forced form")
            first.remove(a)
        first = left_places + sorted(first)
    else:
        first = None
    for step in range(rank):
        u.append([bool((first[step] if first else left_places[step]) & (1 << i))
                  if first or step < len(left_places) else enc.var() for i in range(n)])
        v.append([bool(right_places[step] & (1 << i)) if step < len(right_places) else enc.var()
                  for i in range(m)])
        w.append([enc.var() for _ in range(width)])
        enc.clause(u[-1])
        enc.clause(v[-1])
    for s in range(len(left_places), rank):
        for a, b in zip(left_places, right_places):
            enc.clause([enc.neg(enc.equal_bits(u[s], a)), enc.neg(enc.equal_bits(v[s], b))])
        if s > len(left_places):
            enc.strict_order(u[s-1][::-1] + v[s-1][::-1], u[s][::-1] + v[s][::-1])

    for left_form, right_form in required_products:
        enc.clause([enc.both([enc.equal_bits(x, left_form), enc.equal_bits(y, right_form),
                              enc.either(out)]) for x, y, out in zip(u, v, w)])

    for i, j in product(range(n), range(m)):
        products = [enc.both([u[s][i], v[s][j]]) for s in range(rank)]
        for degree in range(width):
            expr = enc.xor([enc.both([p, w[s][degree]]) for s, p in enumerate(products)])
            enc.clause([expr if degree == i+j else enc.neg(expr)])

    def active_forms():
        return [
            {a: [enc.xor([row[i] for i in range(cols) if (a >> i) & 1]) for row in side]
             for a in range(1, 1 << cols)}
            for side, cols in ((u, n), (v, m))
        ]

    if constrain or cross_support or wang or left_min_word or right_min_word:
        support = active_forms()
    if left_min_word:
        constrain_min_word(enc, w, support[0][left_min_word], left_min_word, m, left_activity)
    if right_min_word:
        constrain_min_word(enc, w, support[1][right_min_word], right_min_word, n, None)
    if constrain:
        for words, minimum in zip(support, (m, n)):
            for active in words.values():
                enc.atleast(active, minimum)
        for a, b in product(left_places, right_places):
            active = [enc.both([enc.neg(enc.equal_bits(x, a)), enc.neg(enc.equal_bits(y, b))])
                      for x, y in zip(u, v)]
            enc.atleast(active, LOWER[min(n, m)-1])

    if cross_support:
        for left in support[0].values():
            for right in support[1].values():
                enc.atleast([enc.both([x, y]) for x, y in zip(left, right)], 1)

    if wang:
        from extensions2 import direction_basis
        from wang_support import bounds

        rows, _ = bounds(wang, m, False)
        for subspace, required in rows.items():
            if n != m:
                # Restrict the left polynomial to degree < 5 before any other constraints.
                if 1 << n not in subspace:
                    continue
                subspace = {x for x in subspace if 0 < x < 1 << n}
            if not subspace or len(subspace) > 7:
                continue
            orthogonal = direction_basis(a for a in range(1, 1 << n)
                                         if not any((a & b).bit_count() & 1 for b in subspace))
            for words in support if n == m else support[:1]:
                active = [enc.either([words[a][i] for a in orthogonal]) for i in range(rank)]
                enc.atleast(active, required)

    if asym_min and n != m:
        raise ValueError("wedge rank requires equal input widths")
    if asym_min:
        wedge = [
            [enc.xor([enc.both([x[i], y[j]]), enc.both([x[j], y[i]])])
             for i, j in combinations(range(n), 2)]
            for x, y in zip(u, v)
        ]
        from pysat.card import CardEnc, EncType
        witnesses = [[enc.var() for _ in wedge[0]] for _ in range(asym_min)]
        for wanted in witnesses:
            selectors = [enc.var() for _ in wedge]
            enc.clause(selectors)
            enc.cnf.extend(CardEnc.atmost(lits=selectors, bound=1, vpool=enc.vars,
                                         encoding=EncType.seqcounter).clauses)
            for choose, row in zip(selectors, wedge):
                for x, y in zip(wanted, row):
                    enc.clause([-choose, enc.neg(enc.xor([x, y]))])
        for mask in range(1, 1 << asym_min):
            enc.clause([enc.xor([row[i] for j, row in enumerate(witnesses) if (mask >> j) & 1])
                        for i in range(len(wedge[0]))])

    if modular:
        for degree in range(1, min(n,m)+1):
            for f in range(1 << degree, 1 << (degree+1)):
                columns = [polynomial_remainder(1 << k, f) for k in range(width)]
                active = [enc.either([enc.xor(
                    [row[k] for k, col in enumerate(columns) if (col >> j) & 1]
                ) for j in range(degree)]) for row in w]
                enc.atleast(active, quotient_bound(f))
    return enc.cnf, (u, v, w)


def read_model(n, factors, model, right_n=None):
    m = right_n or n
    assignment = set(model)
    def value(row):
        return sum((x if isinstance(x, bool) else x in assignment) << i
                   for i, x in enumerate(row))
    terms = [(bits(value(u), n), bits(value(v), m), bits(value(w), n+m-1))
             for u, v, w in zip(*factors) if value(w)]
    if coefficient_errors(n, terms, m):
        raise ValueError("candidate failed coefficient verification")
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("rank", type=int)
    parser.add_argument("--right-size", type=int)
    parser.add_argument("--conflicts", type=int, default=200000)
    parser.add_argument("--without-constraints", action="store_true")
    parser.add_argument("--modular", action="store_true")
    parser.add_argument("--cross-support", action="store_true")
    parser.add_argument("--wang", type=Path, help="one-sided orbit-table constraints up to dimension 3")
    parser.add_argument("--asym-min", type=int, default=0, help="restrict to a minimum wedge-span rank")
    parser.add_argument("--mark-product", nargs=2, type=int, action="append", default=[],
                        metavar=("LEFT", "RIGHT"), help="require this product in the normalized list")
    parser.add_argument("--first-support", nargs="+", type=int)
    parser.add_argument("--left-min-word", type=int, help="fix an input with exactly right-size active forms")
    parser.add_argument("--right-min-word", type=int, help="fix a right input with exactly n active forms")
    parser.add_argument("--left-activity", type=int, help="fix the activity mask at --left-min-word")
    parser.add_argument("--encode-only", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--dimacs", type=Path)
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    from pysat.solvers import Solver

    if not 2 <= args.n <= 7 or args.rank < 3 or args.conflicts < 0 or not 0 <= args.asym_min <= 5:
        parser.error("unsupported problem size or limits")
    if args.right_size is not None and not 2 <= args.right_size <= 7:
        parser.error("invalid right size")
    if args.wang and args.right_size not in (None, args.n) and (args.n, args.right_size) != (5, 6):
        parser.error("rectangular Wang inequalities are provided for 5×6")
    if any(not 0 < u < 1 << args.n or not 0 < v < 1 << (args.right_size or args.n)
           for u, v in args.mark_product):
        parser.error("marked product outside the input widths")
    if args.first_support and (len(args.first_support) != args.rank or
                               any(not 0 < x < 1 << args.n for x in args.first_support)):
        parser.error("invalid first support")
    if args.left_min_word is not None and not 0 < args.left_min_word < (1 << args.n):
        parser.error("left minimum word must be nonzero and fit the input width")
    if args.right_min_word is not None and not 0 < args.right_min_word < (1 << (args.right_size or args.n)):
        parser.error("right minimum word must be nonzero and fit the input width")
    if args.left_activity is not None and (
        args.left_min_word is None or not 0 <= args.left_activity < (1 << args.rank)
        or args.left_activity.bit_count() != (args.right_size or args.n)
    ):
        parser.error("activity mask requires a left minimum word and exact weight")
    if args.encode_only and args.dimacs is None:
        parser.error("--encode-only requires --dimacs")
    clauses, factors = tensor_problem(args.n, args.rank, not args.without_constraints,
                                      args.modular, args.first_support, cross_support=args.cross_support,
                                      wang=args.wang, asym_min=args.asym_min, right_n=args.right_size,
                                      left_min_word=args.left_min_word, left_activity=args.left_activity,
                                      right_min_word=args.right_min_word, required_products=args.mark_product)
    if args.dimacs:
        clauses.to_file(str(args.dimacs))
    print(f"n={args.n} m={args.right_size or args.n} budget={args.rank} clauses={len(clauses.clauses)} vars={clauses.nv} "
          f"constraints={not args.without_constraints} modular={args.modular} "
          f"fixed_support={bool(args.first_support)} cross_support={args.cross_support} "
          f"wang={bool(args.wang)} asym_min={args.asym_min} left_min_word={args.left_min_word} "
          f"right_min_word={args.right_min_word} left_activity={args.left_activity}", flush=True)
    if args.mark_product:
        print(f"marked products: {args.mark_product}", flush=True)
    if args.encode_only:
        return
    with Solver(name="glucose4" if args.proof else "cadical195",
                bootstrap_with=clauses, with_proof=bool(args.proof)) as solver:
        if args.conflicts:
            solver.conf_budget(args.conflicts)
            status = solver.solve_limited()
        else:
            status = solver.solve()
        print(f"{ {None:'LIMIT', False:'UNSAT', True:'SAT'}[status] } "
              f"conflicts={solver.accum_stats()['conflicts']}", flush=True)
        if status is True:
            terms = read_model(args.n, factors, solver.get_model(), args.right_size)
            used_pairs = {(a,b) for a,b,_ in terms}
            if any((bits(u,args.n), bits(v,args.right_size or args.n)) not in used_pairs
                   for u,v in args.mark_product):
                raise ValueError("model lacks a required nonzero-output product")
            if args.output:
                sizes = str(args.n)
                if args.right_size and args.right_size != args.n:
                    sizes += f" {args.right_size}"
                args.output.write_text(f"{sizes} {len(terms)}\n" +
                                       "".join(" ".join(row)+"\n" for row in terms))
        if status is False and args.proof:
            args.proof.write_text("\n".join(solver.get_proof() or ["0"])+"\n")


if __name__ == "__main__":
    main()
