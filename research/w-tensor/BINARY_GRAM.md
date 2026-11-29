# Ordinary lower bound for products of binary forms

Let $F_i$ be a finite nonempty family of nonzero binary forms of degrees $d_i>0$ over an algebraically closed field of characteristic zero. Let $c_i$ be the smallest homogeneous degree of a nonzero apolar relation and $r_i$ the symmetric rank of the individual form. With every original binary mode kept separate, Lean proves

\[
R_{\mathrm{ord}}\left(\bigotimes_i F_i\right)
\ \ge\ \prod_i c_i+\sum_i(r_i-c_i)\prod_{j\ne i}c_j .
\]

The inputs are just the $d_i+1$ entries of each form, indexed by weight. In ordinary polynomial notation the coefficient of $x^{d_i-j}y^j$ is $\binom{d_i}{j}$ times the entry of weight $j$. A length-$r$ ordinary decomposition assigns a separate binary vector to each slot of each atom. The proof allows zero coordinates and arbitrary coefficients. [Rank definitions and theorem](lean/BinaryRank.lean) · [Claims and commands](CLAIMS.md)

## From an original form to a row test

The coefficient list defines a functional $\mu$ on polynomials of degree at most $d$. A homogeneous degree-$c$ relation has an affine representative $g$ of degree at most $c$ and satisfies $\mu(gQ)=0$ for $\deg Q+c\le d$. The rectangular catalecticant gives $1\le c\le\lfloor d/2\rfloor+1$. Choose $u$ with $g(u)\ne0$. Homogenized translation followed by coordinate reversal sends $g$ to a relation of exact affine degree $c$ that can be scaled to monic. The two substitutions are inverse on polynomial tests. Applying the change slot by slot preserves the atom labels even when some vector has a zero first coordinate. [Change of coordinates](lean/BinaryChart.lean)

Put $n=c-1$. The monic recurrence and minimality give an invertible $H=(\mu(X^{a+b}))_{0\le a,b\le n}$. For a separable relation, interpolation on its roots writes the form in $c$ powers. Otherwise write $g=(X-\alpha)^2 Q$. Reserve $n$ left and $n$ right slots, leaving $h=d-2n$ hinge slots. Take the two left tests $U=Q$, $D=(X-\alpha)Q$, and choose a right monomial that pairs nontrivially with $D$ under $H$. A single double factor suffices irrespective of the multiplicities at the other roots. In the separable case the remaining $d-2n$ slots are passive. [Apolar chart](lean/BinaryApolarity.lean)

For completeness the proof constructs a separable relation of complementary homogeneous degree $d+2-c$. Inverting $H$ gives $P$ dual to the top coefficient on degree $\le n$. If $g$ and $P$ shared a root $\alpha$, pairing $P$ against $g/(X-\alpha)$ would give both 1 and 0. Multiplying $g$ by a power of a linear factor away from the zeros of $P$ gives a monic $B$ of the complementary degree. The pencil $B+tP$ is separable away from finitely many critical values, as witnessed by $B'P-BP'\ne0$. Interpolation on a good member gives the original form in at most $c+h$ powers. This proves $r-c\le h$ and supplies a witness that the symmetric minimum is attained. [Sylvester argument](lean/BinarySylvester.lean)

## One Gram matrix for the whole decomposition

The basic labels are all tuples of left exponents, giving $C=\prod_i c_i$ rows. An extra family at hinge $h$ in block $i$ has $\prod_{j\ne i}c_j$ rows. For an atom write $a_h$ for its zero coordinate and $b_h$ for its one coordinate after subtracting $\alpha a_h$. Put $w_h=(1-t_h)a_h+t_hb_h$. Each side polynomial uses a representative bit pattern for each exponent on its own slots. The resulting moments follow by multilinearity with no equality assumed between the vectors on different slots.

For every right test $Y$, and arbitrary choices of the other hinge weights, the known contractions give
\[
 \langle U b_hY\rangle=\langle D a_hY\rangle,\qquad
 \langle D b_hY\rangle=0 .
\]
The brackets include the other hinge weights. The first equality moves $X-\alpha$ between disjoint slots of the same form. The second is precisely the apolar relation; the degrees of the other tests are bounded in the proof. Use the corrected extra row $(1-t_h)b_h U/w_h-D$. When the column is basic or belongs to a different hinge, its factor $w_h$ cancels this denominator and both identities eliminate the entry. This includes different hinges of the same form. At its own hinge the column instead uses $b_h$, and the uncorrected pole block has summands proportional to $U Y b_h^2/w_h$. If $b_h=0$ its numerator vanishes and the cleared denominator may be set to 1. [Derivation for arbitrary atoms](lean/BinaryProduct.lean)

## Simultaneous nonvanishing

The determinant of the basic block is nonzero at $t=0$. For each hinge $h$ multiply its pole block by the product of its denominators. At $t=e_h$ every active denominator is nonzero, and its determinant specializes to a nonzero scalar times the determinant of the anchor block. That anchor is a nonzero scalar multiple of the tensor product of the other Hankel matrices. Thus each cleared determinant is a nonzero polynomial in the **same** polynomial ring. The basic determinant, all cleared determinants, all denominators and every $1-t_h$ have nonzero product. An infinite field admits an evaluation where this product is nonzero. None of the individual test points needs to work for every block.

At this common point, upper triangular column operations remove the rectangle from the basic rows to the extra columns. Every diagonal block stays invertible. The resulting matrix still factors through the original $r$ atoms, giving $C+\sum_i h_i\prod_{j\ne i}c_j\le r$. Together with the individual power budgets this proves the stated bound. The abstract matrix lemma accepts moment hypotheses; the intrinsic tensor theorem proves them for the input forms. [Gram matrix and specialization](lean/BinaryGram.lean) · [Application to all binary forms](lean/BinaryRank.lean)

A reproducible example uses 84 elementary terms for three forms of degrees 6, 5 and 2. In the first two forms each tangent term changes a single slot. The checker reconstructs all 8,192 separate entries, uses one parameter vector $(2,4,5)$, and obtains block ranks $(18,6,6,6)$ after the column correction. This tests two hinges in the same block and a third in a different block. [Exact arithmetic checker](check_binary_gram.py)

The general upper bound uses an additional construction of nodes and weights. Its verification status is recorded separately. [Quadrature](QUADRATURE.md)
