# What the polynomial Lean theorems say

## The gate minimum

For two length-$n$ vectors of bits, output $d$ is
$\bigoplus_{i+j=d}(a_i\land b_j)$, for every $0\le d<2n-1$.
Thus the output contains all the coefficients of the ordinary product in
$\mathbb F_2[x]$. Left and right input coordinates can vary independently.

| Lean object | Mathematical meaning |
|---|---|
| `PolyCircuit.MulCirc n`, `Multiplies c` | A Boolean circuit has two length-$n$ inputs and $2n-1$ outputs. Correctness quantifies over **every** assignment to the two inputs and every output coordinate. |
| `Circuit.wire`, `Circuit.xor`, `Circuit.and` | A wire selects an existing signal. It may duplicate it and costs zero. Two-input XOR and two-input AND cost one each. There is no constant-one input. |
| `Circuit.linear`, `XorNet.valid` | A schedule with $s$ gates costs $s$. Each XOR refers only to input signals and earlier signals. Multiple outputs may select the same signal. The validity proof checks all references and the number of outputs. |
| `Circuit.then`, `beside`, `copies` | Series and parallel composition add costs. Making $r$ independent copies charges $r$ times the child cost. These rules do not charge extra for fanout within a copy. |
| `Optimal n k`, `M n` | Some correct circuit has cost $k$ and every correct circuit has cost at least $k$. An explicit schoolbook circuit and well-ordering prove existence. `M_optimal` applies this property to the chosen $M(n)$. |

A topological ordering represents an ordinary finite XOR/AND circuit in
this syntax. Carry the available signals forward by free wires, append the
next two-input gate and select the desired outputs at the end. Conversely,
unfolding each constructor yields an ordinary circuit with the stated gate
count. This correspondence with the conventional gate model is a mathematical
reading of the constructors. The checked minimum and transfer are phrased
in Lean's staged circuit syntax. [Gate semantics and minimum](BlockCircuit.lean) ·
[Schedule validation](XorNet.lean) · [Convolution](Correctness.lean)

## The recurrence and its scope

Let $T_L,T_R$ be the two input XOR schedules, $R$ the schedule for a single
output column and $E$ the schedule for overlapping columns. Bars count XOR
gates. Given **any** correct length-$m$ child of cost $g$ and $m>0$,
the transfer constructs a correct length-$nm$ circuit of cost

$$
r g+m(|T_L|+|T_R|)+(m-1)|E|+|R|.
$$

For residues $j=0,\ldots,m-2$, a degree-$(sm+j)$ coefficient combines the
low coefficient $j$ of one block column with coefficient $m+j$ from the
previous column. $E$ implements that joint map. For $j=m-1$, the previous
column would need child degree $2m-1$, beyond the product. One copy of $R$
suffices. This includes $m=1$, for which there are no copies of $E$.
The four public bounds instantiate the construction with a minimum-cost child.

| Theorem (prefix `PolyCircuit.`) | $r$ | XORs in $T_L,T_R,R,E$ | Upper bound on $M(nm)$ |
|---|---:|---|---|
| `P6.reduced_bound` | 17 | 13, 13, 29, 54 | $17M(m)+80m-25$ |
| `P7.reduced_bound` | 22 | 17, 17, 38, 67 | $22M(m)+101m-29$ |
| `P8.reduced_bound` (fixed NIST matrices) | 26 | 24, 24, 51, 85 | $26M(m)+133m-34$ |
| `Jet8.bound` (jet construction) | 26 | 24, 24, 49, 85 | $26M(m)+133m-36$ |

The scalar identities for each input basis pair and each output, together with
the overlap identities, are fields of `Split`. The Lean proofs supply them
from the gate schedules. Each transfer theorem gives both the exact cost of
the constructed circuit and correctness on all inputs. The minima give
upper bounds. The optimum XOR cost of these recombinations can be smaller.
[Transfer and assembly](BlockCircuit.lean) · [Fixed NIST matrices](ReducedRecurrences.lean) ·
[Jet construction](JetRecurrence.lean)

Find–Peralta and Çalık et al. include a constant-one source in the gate
basis. The Lean minimum ranges over circuits without this source. To obtain
the bound in the published model, take an optimal child in that model and
wire each copy between the same input and output schedules. These schedules
use only XOR gates. This circuit argument gives the same overhead even if
the child uses a constant. Lean checks the cost and correctness of the
construction for children in its own circuit type.
[Find–Peralta, §§1, 4.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC6774206/) ·
[Çalık et al., §1 and Fig. 2](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) ·
[Cost comparison](LINEAR.md#lean-とコストの照合)

## The eight-to-seven implication

For $H_d[i,j]=[i+j=d]$, the coefficient of degree $d$ in a product is
$a^{\mathsf T}H_d b$. One product of arbitrary independent linear forms is
a matrix $u v^{\mathsf T}$. Thus a length-at-most-$b$ bilinear scheme is
equivalent to at most $b$ such matrices whose binary span contains every
$H_d$. Choosing the subset for each output degree gives its output weights.
Lean's `HasScheme n b` packs matrices row by row into bit strings and
`Spans` recursively chooses whether to XOR each generator. A zero generator
is allowed and may be deleted. `Simple` tests only the low $n^2$ bits.
Truncating every generator preserves the required slice identities, and any
ordinary matrix has a packing with zero high bits. [Packed definitions](RankTransfer.lean) ·
[Output slices and exchange](RankExchange.lean)

For **every** natural $r$, `RankExchange.eight_to_seven` takes a scheme for
the full $8\times8$ product of length at most $r+2$ and returns one for the
full $7\times7$ product of length at most $r$. The factors on the two sides are chosen independently.

1. Include the three independent rank-one evaluation matrices at zero, infinity
   and one by simultaneous basis exchange. The new list has the same span
   and length. Its remaining generators are drawn from the original list.
2. Set the left input to $xA(x)$ and the right input to $B(x)$, with
   $\deg A,\deg B\le6$. The submatrix projection keeps old rows 1–7 and
   columns 0–6. The zero evaluation vanishes on the left and the leading
   evaluation vanishes on the right. Evaluation at one survives. A projected
   product is still a product, possibly zero.
3. The old degree-$(d+1)$ slice maps to the degree-$d$ seven-term slice for
   $0\le d\le12$, since $(xA)B=x(AB)$. Delete the two zeros. At most $r$
   generators remain, and their span covers all thirteen outputs.

Consequently `eight_excludes_22` proves the implication
$\neg\mathrm{HasScheme}(7,20)\Rightarrow\neg\mathrm{HasScheme}(8,22)$.
The numerical premise comes from the separate finite computation in
[RANK.md](RANK.md#excluding-twenty-products-by-pair-sums). Combining it
with this theorem and the 26-product construction gives the interval 23–26
at verification level C.

## Kernel evidence

The complete output of `#print axioms` for this artifact is recorded in
[lean-axioms.txt](lean-axioms.txt) in sorted order. The four gate bounds
use `propext`, `Classical.choice` and `Quot.sound`. The two rank-transfer
statements use `propext` and `Quot.sound`. The local Lean sources contain
no `sorry`, `admit`, `native_decide` or project-defined axiom. The pinned
kernel is Lean 4.19.0 at commit `6caaee842e9495688c1567e78c0e68dbb96942aa`.
[All-module replay](verify_all.sh) · [Verification levels](CLAIMS.md)
