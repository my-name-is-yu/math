# Last output columns of an eleven-AND Mul₅ circuit

The final AND contributes a column \(c\) to the nine polynomial output coefficients. If \(c=0\), the gate can be removed. For a nonzero column the eight quadratic outputs of the quotient by \(\langle c\rangle\) must already be available from the first ten gates. This statement uses the actual output readout of the circuit.

There are 66 distinct columns of the form \(c=g r\), where \(0\ne g\) has degree at most two, \(r\ne0\) has degree at most six and is a multiple of one of the three irreducible quartics. For each column choose \(a,b,c',d\) of degree at most one with \(ad+bc'=g\). Substitute \(A=aP+bQ\), \(B=c'P+dQ\), with four-coefficient inputs \(P,Q\). The cross term is \(gPQ\), and the square terms are affine functions of the input bits. After quotienting the nine-bit output by the last column, the restricted quadratic output dimension is six. The quotient of \(gPQ\) still determines \(PQ\) modulo the selected quartic. This gives all four outputs of GF(16) multiplication by a free linear readout. The checker verifies each readout and its rank on all 256 restricted inputs and checks the change of field basis.

The affine restriction bound for the eight-output quotient gives at least \(9+(8-6)=11\) gates **before** the final AND if the unrestricted GF(16) cost is nine. Thus these 66 columns are excluded from an eleven-gate circuit, for any chronological gate history. The unrestricted GF(16) lower bound includes a written schedule reduction; this application inherits that P dependency. The count, ranks and readouts are C. [Restriction theorem](AffineRestriction.lean) · [GF(16) dependence](eight-input-lifts/CLAIMS.md)

```sh
python3 -B research/mul5/verify_field_terminal.py
```
