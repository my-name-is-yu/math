# 法4での行列式表示

## 1　何を表示するか

$R$ を単位元付き可換環、$X=(x_{ij})$ を独立な $N^2$ 変数とし、$\mathrm{per}_N=\sum_{\sigma\in S_N}\prod_i x_{i,\sigma(i)}$ とする。$H_R(f,m)$ は、ある $m\times m$ 行列 $M$ が存在し、各成分が $c_0+\sum_{ij}c_{ij}x_{ij}$（全係数は $R$）、かつ **$R[X]$ で** $\det M=f$ であることを表す。$dc_R(f)$ はこのような $m$ の最小値、$dc_K(N)=dc_{\mathbb Z/2^K\mathbb Z}(\mathrm{per}_N)$。添字2は法4を表す。従来の上界と障壁の宣言では $U_K(N)=1+K N^{4K-1}$ と書く。

Lean は最小値を導入する代わりに $H_R$ を直接述べる。サイズを大きくするには単位行列を直和すればよい。有限環上では点での評価だけでは定義を満たさない。例えば $2x(x-1)$ は法4の全点で零を取るが、二次係数は2である。generic と HasSize, 10–15行・pad_size, 42行

### 主要5定理の定義照合

すべての行で同じ $H_R$ を用いている。入力行列の成分はそれぞれ別の変数であり、表示行列には定数、変数の再利用、任意の係数の一次結合を許す。次数条件から実際に定数項と一次係数で元の多項式を復元する補題がある。係数の符号化は各成分につき $N^2+1$ 個で、定数は `Option.none` に対応する。affine_coefficients, 8行・Param, pencil, encoded, 6–22行

| 照合した宣言 | 定義を展開した量化 |
|---|---|
| `DCAudit.three_exact` | $H_{\mathbb Z/4}(\mathrm{per}_3,7)\ \land\ \forall m,\ H_{\mathbb Z/4}(\mathrm{per}_3,m)\Rightarrow7\le m$。等号の両側を含む。 |
| `DCHessian.modFour_quadratic` | $\forall N\ge2,\ \forall m,\ H_{\mathbb Z/4}(\mathrm{per}_N,m)\Rightarrow N+\binom{N-1}{2}\le m$。表示の対称性・正規形・持ち上げ可能性を仮定しない。 |
| `DCLadder.modFour_upper` | $\forall N,\ H_{\mathbb Z/4}(\mathrm{per}_N,N^3(N^2+2)+1)$。指定サイズで一つの表示が全入力を同時に扱う。 |
| `IntercyclicDC.affine_all` | 全ての $N,K\ge0$ で、$m\le8\cdot4^K(N+1)^{2K}$ の形式的 affine 表示が存在する。 |
| `DCBarrier.fixed_precision_upper` | $\forall N,K\ge1,\ \exists m\le U_K(N),\ H_{\mathbb Z/2^K}(\mathrm{per}_N,m)$。$N,K$ を固定してから表示を選ぶ。 |
| `DCBarrier.fixed_precision_barrier, separator_precision` | 前者の仮定は同じ環・同じ $N$ で全サイズ $m<b$ を排除すること。後者の仮定は全 $m\le U_K(N)$ と各サイズの**全ての整数係数配列**についての消滅。結論は整数の整除性である。 |

**2次での照合。** $M=\bigl(\begin{smallmatrix}a&-b\\c&d\end{smallmatrix}\bigr)$ を代入すると、行列式の $ad,bc$ の係数はともに1で他は0となる。$ad$ の係数1は任意の非自明な係数環で残り、サイズ0または1ではその次数に届かない。この同じ証人と下界を Lean で再読・再検査した。two_witness, two_lower, 21–46行

## 2　無条件の定理と証明の読み方

各行の「Lean」は標準の公理の下での定理を表す。外部論文との対応は第5節で扱う。

| 環・仮定と結論 | 証明の仕組み・宣言 |
|---|---|
| $K\ge1$ で $dc_K(2)=2$。Lean | 上の符号を変えた2次行列と次数の下界を合わせる。ModFourDC.two_exact, 42行 |
| $dc_2(3)=7$。Lean | 7行の整数表示を還元する。逆向きには法4での局所的な係数比較で法2還元の原点の出力余階数を高々1にし、正規形と有界階数部分空間の次元評価を適用する。DCAudit.three_exact, 19行・ModFourDC.seven_witness, 84行 |
| $11\le dc_2(4)\le15$。両端とも Lean | 下端は二元体の階数1の基点で係数を比較する。上端は4列から未使用の列を一つ選ぶ4段の経路和。内部14状態を単位上三角ブロックに置き、終端と始端を合わせた15行の行列式にする。任意の非自明な可換環で、一般行列の形式多項式が全次数1以下の成分によって表示される。整数、法4、法8が含まれる。DCLadder.four_unconditional・GrenetFour.pencil_det・GrenetFour.fifteen_witness |
| $N\ge3$ で $2N+1\le dc_2(N)$。Lean | $3\times3$ の変数ブロックと単位ブロックに制限して3次の局所正則性を得る。その点に平行移動した表現に次元評価を適用する。DCLadder.modFour_lower, 45行 |
| $N\ge2$ で $N+\binom{N-1}{2}\le dc_2(N)$。Lean | 滑らかな矢型の零点で表示側の偏極は幅 $2m$ を経由する。入力側は同じ制限行列に $2N$ 個の単元と $(N-1)(N-2)$ 個の2倍の単元を持ち、それぞれが幅1を消費する。相異なる重みを取る係数拡大は証明内で構成する。DCHessian.modFour_quadratic, 9行・段ごとの証明 |
| $N>0$ で $dc_2(N)\le (N+1)((32+16\lfloor\log_2 N\rfloor)N^2+4N+4)+1$。Lean | 二進分割の深さを $1+\lfloor\log_2 N\rfloor$ に取る。次の行には以前の別構成も記す。DCExp.modFour_cubic_log |
| 全 $N$ で $dc_2(N)\le N^5+2N^3+1$。Lean | Bird の行列式計算に反転対を一組記録する状態を加える。法4では一次の反転補正までで足り、層状の線形遷移を境界行と列の付いた一つの affine 行列式にする。DCLadder.modFour_upper, 11行 |
| $dc_K(N)\le 8\cdot4^K(N+1)^{2K}$。Lean | 行ごとの反転数の偶奇を先頭の印で展開する。最後の2ビットを制限付き Jacobi の式でまとめて読み、それ以外の各段では行と行き先のみを選ぶ。IntercyclicDC.affine_all |
| $N,K\ge1$ で $dc_K(N)\le U_K(N)$。Lean | $t<K$ 個の反転対を固定する。端点の行とその行き先を指定した符号付き和は、不要な成分を零にした行列式。枝数は $KN^{4(K-1)}$ 以下。枝を並列に扱う Bird の構成が $1+N^3\cdot\text{枝数}$ 行を使う。DCBarrier.representation, 42行・DCBarrier.fixed_precision_upper, 43行 |
| 固定精度での排除の上限。$N,K\ge1$ で $\forall m<b,\ \neg H_{R_K}(\mathrm{per}_N,m)$ なら $b\le U_K(N)$。Lean | 直前の上界の証人を排除できないため。法4では専用の上界に入れ替えられる。標数0の論証の途中で法2を使うだけではこの仮定を満たさない。DCBarrier.fixed_precision_barrier, four_barrier, 70–79行 |
| 整数の分離多項式の障壁。$N,K\ge1$、整数係数多項式 $P$ の引数を任意に指定した単項式係数とする。全 $m\le U_K(N)$ の全整数 affine 行列の行列式で $P$ が零なら、$2^K\mid P(\mathrm{per}_N)$。Lean | ある一つのサイズで法 $2^K$ 表示があり、そのサイズで整数上の消滅があれば十分。係数を整数に持ち上げ、行列式の係数抽出と $P$ の評価を還元写像に通す。$P$ の次数・回路サイズに制限はない。整数として $P(\mathrm{per}_N)=0$ という結論は含まない。DCBarrier.obstruction, separator_divisible, separator_precision, 10–43行 |
| 固定 $N,m$ で、各精度でサイズ $m$ の表示が存在することと、$\mathbb Z_2$ 上でサイズ $m$ の表示が存在することは同値。Lean | 各精度の解集合は有限で、整合性を先に仮定しなくても逆極限に解を取れる。各成分の係数を2進整数にし、全ての形式係数を比較する。Lean の $\forall K$ は、条件が自動的な法1も含む。DCBarrier.all_precisions_iff, 67行 |
| 3次の特定の8行表示は、どの affine な係数補正でも法8へ持ち上がらない。Lean | 整数上の誤差は $-4x_{21}x_{22}$（1始まり）。法8で任意の補正 $4H$ を加えても、二変数の断面上の誤差を全て消せない。一方7行の整数表示は全精度で使える。ModEightFixedPencil.fixed_det, 27行・fixed_mod_four, no_polynomial_correction, 124・142行 |

ここで $R_K=\mathbb Z/2^K\mathbb Z$。複素数上でサイズ $m$ の表示が排除されれば、固定 $N,m$ である有限精度でも排除される。さらに $N,K\ge1$、$m\ge U_K(N)$ ならその精度は $K$ より大きく取れる。証明は2進表示の有限個の係数を標数0で特殊化し、逆極限の同値、サイズの拡張、精度の単調性を用いる。DCBarrier.complex_failure_detected, detected_above, 35・56行
