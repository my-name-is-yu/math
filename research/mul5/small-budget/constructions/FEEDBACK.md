# A seventh gate using the two previous quadratic returns

Start with either published six-input, six-gate history: the one giving the four outputs F or the one giving the five outputs G. The target in this experiment retains the *entire* five-dimensional quadratic kernel of that history, including the two returns. Append an AND of any two available quadratic-or-lower wires. When its part of degree at least three equals the original nonzero high part, retain the new quadratic return as well. [F coefficient table](../../transfer-followup/circuits.json) · [G coefficient table](../../rank-one-budget/transfer-gap/certificate.json)

Write the six original AND values in chronological order as u,v,w,h,j,k. The available low wires are the affine functions and the span of u,v,w,h+j,h+k. Modulo constants on six inputs their dimension is eleven. A change of basis within a two-dimensional factor space and complementary polarities change the product only by low wires, since multiplying a Boolean value by itself preserves it. There are 698,027 such factor planes, computed as (2047 × 2046)/6. Dependent factors modulo constants always have quadratic product.

| Start history | Planes with the original high part | Distinct returned cosets including zero | Exact Q=7 | Exact Q=8 |
|---|---:|---:|---:|---:|
| F | 16 | 13 | 6 | 7 |
| G | 16 | 13 | 13 | 0 |

The last two columns count distinct cosets of the old quadratic kernel, in the coordinates of the given history. In both charts every one of the sixteen qualifying planes lies inside the span of the original six inputs and u,v,w. The two earlier returns were available for both factors throughout the enumeration. The tables give the exact outputs, including affine terms, at every input. For each of the twelve nonzero cosets the target has dimension six. If seven flat products span it, their image modulo the target has dimension at most one. The independent checker enumerates all 651 blades, groups them into quotient classes and tests the span from the zero class and each other class in turn. The lower bound seven on the old kernel follows from the published F or G lower bound. The finite census and explicit circuits have level C. [Coefficient tables](feedback-circuits.json) · [Search](feedback_generate.py) · [Independent verifier](feedback_verify.py)

Each nonzero returned coset has exact unrestricted cost seven. A circuit with six gates spanning six independent quadratic outputs has higher rank zero, but its quadratic cost would then be at most six. For the zero coset the unrestricted cost stays six. Thus the exact (M,Q) counts among the thirteen **distinct** targets are one (6,7), five (7,7) and seven (7,8) for F, and one (6,7) and twelve (7,7) for G. This deduction has level P.

## Unused input coordinates and other seventh gates

The high part of the fourth gate h has degree four in both histories. A new input-linear direction in the two low operands can be chosen as a fresh coordinate e. If it is the sole new direction, a shear makes the old factor L independent of e and the other factor e+P. To match the old high part, the coefficient L of e must be affine. Then (e+P)L has degree at most three, since P is quadratic. With two new coordinates e,f, the coefficients of e and f in (e+P)(f+R) force the old supplements R,P to be affine. The product has degree at most two. Consequently the census of returns with the original high part also covers all padded input counts, including seven and eight. This reduction has level P.

For an arbitrary single appended AND, a new independent high part gives no new quadratic readout. A low-by-low gate with low output can be appended to a seven-product realization of the old kernel, using semantic flattening. If at least one operand uses the old high class and the high rank stays one, the high-operand step in the published rank-one theorem costs at most one extra affine product. It keeps the original anchor h symbolically and uses its two operands from the old low bank. Thus every full quadratic kernel obtainable from either history by appending one gate has at most eight flat products. If the old kernel grows, its dimension is six and its unrestricted cost is seven by the preceding dimension argument. If it does not grow, the old values (6,7) hold. The deduction is P and concerns the full readout space. [One-product high-operand step](../../rank-one-budget/CLAIMS.md)

## Reproduce

Run these commands from this directory.

```sh
python3 -B feedback_generate.py | cmp - feedback-circuits.json
python3 -B feedback_verify.py
```

The search represents functions as truth tables. Independently, the verifier multiplies ANF monomials by union of their variable sets and reconstructs the entire qualifying bank. It separately executes every supplied circuit at all 64 input assignments. In each coefficient record the two general operand masks select from the six inputs, then u,v,w,h+j,h+k. Each flat gate is a pair of six-bit input masks. The six output masks use inputs then flat gates and recover u,v,w,h+j,h+k,h+appended in that order.
