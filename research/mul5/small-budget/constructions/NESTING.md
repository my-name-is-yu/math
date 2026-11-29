# Substituting the outputs of one quadratic witness into another

Write F for the four-output witness and G for the five-output witness, both on six inputs. The tests below use their published coefficient tables and retain every outer output. A return is one of the last two outputs, obtained by XORing high gates and, in F, adding a prefix wire. Output combinations are taken modulo affine functions. [F coefficients](../../transfer-followup/circuits.json) · [G coefficients](../../transfer-gap/certificate.json)

## Independent inner variables

**P, using a C matrix-rank computation.** For either outer witness, choose any linear coordinate basis of its six-dimensional input space V. Replace between one and five of its input coordinates by inner quadratic functions on a separate set of variables whose quadratic symbols are independent. Leave the complementary coordinates as independent fresh variables. At least one final output has a cubic mixed monomial. The inner functions may have arbitrary affine parts.

Indeed, let S be the replaced input directions and T the complementary fresh directions. The vector of quadratic monomial coefficients of the inner substitution ranges over a spanning set of S, by independence. The coefficient of a fresh variable in a quadratic outer output has inner quadratic symbol obtained by pairing these vectors with the fresh direction using the outer polar form. If every cubic mixed monomial vanished, all the outer polar forms would annihilate S×T. The projection A onto S along T would then satisfy B(Ax,y)=B(x,Ay) for each polar form B. The checker builds the simultaneous linear system in the 36 entries of A from actual circuit evaluations. Its rank is 35 for F and for G. Only zero and the identity solve it, while the projection for a proper nonempty split is neither.

There is also a restriction without disjointness. **P.** Let the substitution be L(x)+v h(x) with L affine, v a fixed direction, and h one scalar quadratic of polar rank at least four. All outer outputs stay quadratic precisely when each B(v,L(x)) has constant value. Indeed the substitution adds h(x) times an affine derivative to each outer output, by h²=h. If the linear part t of that derivative is nonzero, vanishing of the cubic symbol requires t∧H=0, with H the quadratic symbol of h. Expanding in a basis starting with t forces H=t∧s, of polar rank at most two. Consequently the only effect in the quadratic case is addition of constant multiples of h to the outer outputs.

## Eight inputs with two fresh tail coordinates

Take six inner inputs x and two fresh bits g,h. Feed the six coordinates (A,B,C,D,g,h) to the outer witness, where A,B,C,D are any ordered independent homogeneous linear forms in x. Add to **each** of the six coordinates an arbitrary linear combination of the inner outputs. There are 63·62·60·56 = 13,124,160 possible labeled quadruples. Counting the substitutions refers to these fixed representatives. Adding affine inner terms to the two fresh tails also leaves the degree conditions below invariant.

For both F and G, the last two outputs, as functions of their six inputs, contain the tail terms Dg+Ah and Cg+Bh, respectively. All other terms are functions of the first four inputs alone. The coefficients of g and h therefore force the first four nonlinear corrections to vanish if the substituted outputs are quadratic. The quadratic symbols of the inner readouts are independent, so their masks must be zero. For the remaining tail corrections H,K the two conditions are exactly that DH+AK and CH+BK both have degree at most two.

For fixed H,K, enumerate the ordered independent pairs (d,a) of six-bit linear forms for which dH+aK is quadratic. An admissible quadruple amounts to two of these ordered pairs spanning planes with zero intersection. The search compares cubic monomial coefficients. The independent verifier reads the original circuit coefficients and compares truth tables after subtracting their quadratic interpolants. It counts pairs of disjoint planes by inclusion-exclusion over the intersection points. The table covers every nonzero pair of masks for which at least one quadruple works. The zero pair works for all 13,124,160 quadruples.

| Inner map | Rank of the two masks | Quadruples per mask pair | Ordered mask pairs |
|---|---:|---:|---:|
| F | 2 | 180 | 6 |
| G | 1 | 20,160 | 9 |
| G | 2 | 36 | 18 |
| G | 2 | 96 | 18 |
| G | 2 | 180 | 6 |

**C** for the finite table, **P** for the reduction from six corrected coordinates. All surviving masks select only inner prefix outputs. In particular, allowing all six coordinates to use the inner returns produces no additional quadratic substitution in this chart. The nonzero counts including quadruple choice are 1,080 for F and 184,896 for G, for either choice of outer witness.

## Seven inputs with one fresh tail coordinate

Use inner coordinates a,b,c,d,e,f, one fresh g, and the outer affine tuple (a,b,c,d,g,f). Permit any of the inner output masks as a correction in each of its six positions. The fresh g coefficient in the two returns forces the corrections in positions c,d to vanish. For both outer witnesses the verifier evaluates every candidate pair of corrections in positions a,b, discarding a pair only when an outer prefix output already has degree above two. For each surviving pair it tests every pair of tail masks on all 128 inputs.

| Inner map | Quadratic substitutions with tail-mask ranks 0, 1, 2 |
|---|---:|
| F | 1, 0, 3 |
| G | 1, 3, 12 |

Every surviving correction to a,b is zero and every tail correction comes from the inner prefix. The counts have level C after the stated P fresh-variable reduction. For example, with inner F, tail corrections (P,Q) yield a quadratic substitution. With these corrections the outer operands called p and q in F reduce to g and f. The same choice works in the eight-input chart with canonical core and tail coordinates g,h.

These results constrain degree under substitution. They give no optimal cost for an arbitrary composition. The seven-input count uses the specified affine tuple, and the eight-input count uses two independent fresh variables in the two tail slots. Reusing only inner variables or putting the fresh directions in a different outer plane can lead to different conditions.

Run from the repository root with Python 3.10 or newer.

```sh
python3 -B research/mul5/small-budget/constructions/nesting_search.py
python3 -B research/mul5/small-budget/constructions/nesting_verify.py
```
