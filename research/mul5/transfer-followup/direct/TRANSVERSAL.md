# A rank certificate for two independent choices on the same records

Let a finite set of records have two vector representations v(e), w(e), over
any field. Write r_V(X) and r_W(X) for their ranks on a subset X. For t≥0,
there are t records independent in both representations if and only if

    r_V(X) + r_W(E \\ X) ≥ t   for every X ⊆ E.

Necessity follows by splitting any such family at X. The following proof
of sufficiency uses induction on t. It does not require a matroid theorem.

Suppose t>0. If some partition X,Y has equality and both terms k=r_V(X)
and t-k=r_W(Y) are positive, consider the restrictions to X, leaving V as is
and quotienting W by span W(Y). For Z⊆X, apply the original inequality to
Z and its complement Y∪(X∖Z). Subtract r_W(Y); the resulting lower bound is
exactly k for the restricted pair. On Y, quotient V by span V(X) and leave W
as is. For Z⊆Y, apply the original inequality to X∪Z and Y∖Z, then subtract
r_V(X). The resulting bound is t-k. Both bounds are smaller than t, giving
independent families of sizes k and t-k by induction. Their union is
independent in V because the family from Y is independent modulo span V(X);
its independence in W follows by the same argument with X and Y reversed.

Otherwise some record e has both vectors nonzero. If none did, assigning all
records with zero V vector to X would give rank sum zero. Remove e and quotient
both spaces by its respective vector. For each partition X,Y of the remaining
records, set a=r_V(X), b=r_W(Y). Let i=1 if v(e) is in span V(X), and let
j=1 if w(e) is in span W(Y). The new rank sum is a+b-i-j. When i=j=0, putting
e on either side gives a+b≥t-1. When exactly one indicator is one, placing
e on the side whose span contains its vector gives a+b≥t. When both are one,
a,b are positive and a+b≥t. Equality would give a forbidden tight partition
with two positive terms, so a+b≥t+1. In each case the new rank sum is at least
t-1. Apply induction and adjoin e. Independence after quotienting establishes
independence of the enlarged family in both representations. The empty family
handles t=0.

For gates indexed by i, use the records (i,s), one for each nonzero projected
factor direction in the subspace P_i. Map (i,s) to the gate's quotient label
and to s. Independent labels force distinct gates. If no match of size five
exists, the proved criterion supplies a partition of the records with rank
sum at most four. Let J be the first label span and K be the second factor
span. All nonzero projected directions of a gate whose label is outside J
must lie in K, as every such record is in the second part. This also covers
gates with zero projected factor space. Conversely such J,K (with dimensions
summing to at most four) certify that a five-match is impossible.
