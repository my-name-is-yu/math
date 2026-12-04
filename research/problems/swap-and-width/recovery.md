# Hint Length in Expander Graphs

## 1. Starting Points (1)–(5)

1. For an edge with d(F,Xⱼ)≤δ, recovery uses μ=eⱼ and λ=0. On each axis, the readout color is the color of the variable on which the reader depends, so the two-color constraint is also satisfied. The additional hint length for this edge alone is 0.
2. On each axis, partition the vertices on both sides into color classes. If every color class has size≤N, summing their boundary sizes and dividing by 2 shows that at least ιN edges are cut. If some color class has size>N, its complement has size<N and contains at least N−M≥N/2 variables, so the boundary of that complement alone cuts ≥ιN/2 edges. This argument does not use balance on the reader side. Averaging over the axes gives Σₑd(F,X)≥ιN/2. The edges with d≤t contribute at most 3Nt=ιN/4, and each distance is ≤1. Thus **at least ιN/4 edges have d>t**. This does not assert that every edge is far.
3. Suppose that for each j∈A there is a corresponding reader F(j) and that B(F(j),δ) contains no variable in A. Fixing the variables outside A to 0, the hint h alone determines the entire restriction x|A. Hence |im h|≥2^{|A|}. This step also holds in the nonlinear setting.
4. Each variable in a reader's ball agrees with that reader on at least (1−δ)u axes. At most M variables agree with the reader on any given axis, so the ball contains at most M/(1−δ) variables. Choosing one far edge per variable incident to a far edge gives at least ιN/12 candidates (δ<t). Draw an arrow from candidate j to another candidate j' if j' lies in the ball of F(j). There are no self-loops, and the outdegree is at most D=M/(1−δ). After forgetting edge orientations, every induced subgraph has average degree at most 2D. A greedy algorithm that selects a minimum-degree vertex and deletes its closed neighborhood at each step yields Ω(N/(1+D)) candidates. If M=O(N^{2/3}), this gives Ω(N^{1/3}). This is the guarantee provided by this estimate. It does not bound what other selection methods using (3) can achieve.
5. Let R have rows rᵢⱼ=eⱼ−μᵢⱼ with rational coefficients. Then Rx is a function of h(x). Set all binary coordinates to 0 except those corresponding to a set of rank R linearly independent columns of R. All 0/1 linear combinations of those columns are distinct. Thus rank_Q R≤log₂|im h|≤B_h. The map λ may be nonlinear. Under the stronger version, R=AH also follows. Rank alone does not guarantee an upper bound on code length in general.

## 2. A Partition That Keeps Balls Intact

Use the full set of vertex labels as the set of centers. The argument below also applies to a pseudometric in which distinct vertices may have the same address. Choose a radius R₀ uniformly from [t/8,t/4] and independently choose a uniformly random permutation of the 2N vertices. Assign each vertex to the first center within distance R₀. Every vertex is itself an eligible center, so this defines a partition, and each part has diameter ≤2R₀≤t/2. Hence the far edges from §1(2) join distinct parts **in every realization of the partition**.

Fix a reader f and consider the probability that its closed δ-ball (restricted to the vertex set) lies entirely in the same part as f. Let m_f(r)=|B(f,r)|. Conditional on R₀=r, if the first center in B(f,r+δ) lies in B(f,r−δ), then every vertex in the δ-ball is assigned to that center. By the triangle inequality, any earlier center outside B(f,r+δ) is out of range of every vertex in the δ-ball. Thus the failure probability satisfies
$$
 \Pr[\text{the ball is split}\mid R_0=r]\le 1-\frac{m_f(r-\delta)}{m_f(r+\delta)}
 \le \ln m_f(r+\delta)-\ln m_f(r-\delta).
$$
By assumption, δ<t/8, so both the numerator and the denominator are at least 1. The function L(r)=ln m_f(r) takes values in [0,ln(2N)]. A change of variables in the integral over I=[a,b]=[t/8,t/4] gives
$$
 \int_I (L(r+\delta)-L(r-\delta))dr
 =\int_{b-\delta}^{b+\delta}L(z)dz-\int_{a-\delta}^{a+\delta}L(z)dz
 \le 2\delta\ln(2N).
$$
Averaging over the radius therefore gives a failure probability of at most 16δ ln(2N)/t≤1/2. The argument uses only the marginal probability for each reader and requires no independence across readers.

## 3. From Cut Edges to Hint Length

Color each part independently red or blue with equal probability. Select a far edge e=(f,Xⱼ) if (a) the entire ball of f lies in the part containing f, and (b) the part containing f is blue and the part containing Xⱼ is red. Condition (a) depends only on the partition. Since the endpoints lie in distinct parts, condition (b) has conditional probability 1/4 given (a). Thus the expected number of selected edges is ≥(ιN/4)·(1/2)·(1/4)=ιN/32. There is a fixed partition and a fixed coloring with at least this many selected edges. Let A be the set of variable endpoints of the selected edges. Since each variable has degree ≤3, we have |A|≥ιN/96. The vertices in A are red, and each corresponding reader's ball is entirely blue. Thus §1(3) applies and the theorem follows. In the rational linear version, choose one selected edge for each variable in A. Restricting R to the corresponding rows and the columns indexed by A gives the identity matrix.

**Stopping Criterion.** For any fixed α>0, the bound M=O(N^{1−α}) implies M≤N/2 for sufficiently large N, and δ=O(N^{−α}) implies δ ln(2N)→0. The theorem forces B_h=Ω(N), which is incompatible with B_h=O(N^{1−α}). No positive fixed α escapes this impossibility result. Outside this regime (for example, when δ≫1/log N), the theorem does not determine whether a construction exists. The fixed δ in Theorem 6 and the δ in Remark 9 both fall outside the small-radius condition of this theorem (sources/p08.txt:34–35, sources/p15.txt:16–19). This impossibility result applies to the specified GIR requirements and gives no time lower bound for SAT.
