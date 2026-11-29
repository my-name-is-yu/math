# Binary polynomial multiplication over F₂

For two polynomials $A,B$ of degree less than $n$, we compute the full list of $2n-1$ coefficients of $AB$. A bilinear algorithm of length $r$ writes $AB=\sum_{s=1}^r u_s(A)v_s(B)C_s$, with independent binary linear forms $u_s,v_s$ and fixed output polynomials $C_s$. General bilinear rank is the minimum possible length. The gate bounds below also count additions.

## Rank and verification level

| Input lengths | Earlier bounds in Wang v11 | This artifact | Evidence |
|---|---:|---:|---|
| 5 × 5 | 13 | **13** | C. Calibration against a known optimum and an explicit 13-term witness. |
| 6 × 6 | 16–17 | **17** | C. Exhaustive exclusion through 16 and a 17-term witness. |
| 7 × 7 | 19–22 | **21–22** | C. Exhaustive exclusion through 20 and a 22-term witness. The proof uses the rectangle $R(6\times7)\ge19$. |
| 8 × 8 | 21–26 | **23–26** | C. The seven-term exclusion and an L restriction theorem yield the lower bound. A known 26-term witness gives the upper bound. |

**L** means Lean checked the stated implication or construction. **C** means the finite parts have executable certificates or exhaustive checks. **P** identifies the written steps connecting the computations to bilinear rank. For example, the coefficient matrices must lie in the span of the chosen rank-one matrices. Restricting the left input to the common kernel of some forms kills every term bearing those forms, counting occurrences. A verified lower bound $L$ on that restricted product therefore permits at most $r-L$ such occurrences. [Claim register](CLAIMS.md) · [Proof](RANK.md#exact-rank-17) · [Primary sources](LITERATURE.md)

The independent implementation starts from the mathematical description in RANK.md. At six terms it reconstructs all 2,825 restricted lower bounds, enumerates every possible left profile and tests the tight output spaces on both sides. In the surviving relative orientations the coefficient of $x$ in $x\cdot 1$ would have to vanish. At seven terms the rectangular bound forces distinct left forms. Capacity bounds and collisions of pair sums then exclude every feasible set of the remaining 17 forms. [Independent replay and coverage](independent/README.md)

## Circuit size

$M(n)$ is the minimum gate count of a correct Boolean circuit for the full product. Two-input XOR and AND each cost one gate. Wires, fanout and reuse of a signal are free. For every positive block length $m$ the following schedules are verified.

| Split and circuit | Upper bound | Lean theorem in `PolyCircuit` |
|---|---|---|
| 6, fixed NIST matrices | $M(6m)\le17M(m)+80m-25$ | `P6.reduced_bound` |
| 7, fixed NIST matrices | $M(7m)\le22M(m)+101m-29$ | `P7.reduced_bound` |
| 8, fixed NIST matrices | $M(8m)\le26M(m)+133m-34$ | `P8.reduced_bound` |
| 8, jet construction | $M(8m)\le26M(m)+133m-36$ | `Jet8.bound` |

NIST published $26M(m)+147m-40$ for eight blocks. The XOR sharing and boundary accounting agree. NIST also allows a constant-one input, which the formal circuit type omits. The same outer schedules can wrap a child circuit in either model. Explicit composed circuits give **6,942 gates at 96 terms** and **11,166 at 128** (C). The earlier comparison values are 6,993 and 11,280. These are upper bounds. [Formal model and transfer](STATEMENTS.md) · [Gate schedules](LINEAR.md) · [Scope of the numerical comparison](LITERATURE.md)

## Reproduce

Use a checkout of the `research/poly8-rank25` branch (PR #1) or the revision you intend to cite. Run from its repository root. The first command checks the upper witnesses in seconds. The second runs just the new independent rank proof with Python 3.12 and a C++20 compiler. The third runs the full suite, including both rank implementations, Lean and SAT proof replay.

```sh
python3 -B research/poly8/verify.py --self-test research/poly8/nist{6,7,8}.txt
./research/poly8/independent/run.sh
./research/poly8/verify_all.sh
```

**Observed time.** On a fresh Debian 12 arm64 container the full command passed in **43 min 27 s**, including **6 min 33 s** for the independent rank replay. This includes downloading the pinned proof tools and external circuits. The short witness check takes less than a second on the audit host.

The full run requires Linux, Bash, Python 3.12 with venv, a C/C++20 toolchain, curl, tar, zstd and sha256sum, with network access to the pinned dependencies and the published circuit archive. [Build and dependency record](DEPENDENCIES.md) · [CI](../../.github/workflows/poly8-verify.yml)

## Limits and research record

The exact rank at seven terms and at eight terms remains open in this artifact. The finite exclusions at 21 or 25 products in particular CRT layouts apply only within those layouts. Timed-out SAT runs and unsuccessful searches supply no general exclusion. [Bounded experiments and notebook](RESULTS.md) · [Complete list of scoped claims](CLAIMS.md)

AI was used to derive the results, implement the verifiers and audit the arguments. The work has not undergone human peer review. [License](../../LICENSE) · [Citation metadata](../../CITATION.cff)
