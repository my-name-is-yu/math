# 符号と悪い巡回の層展開

## 恒等式

$w(\sigma)=\prod_i A_{i,\sigma(i)}$ とする。非負整数の統計量 $s$ が全置換で $(-1)^{s(\sigma)}=\operatorname{sgn}(\sigma)$ を満たすとき
$$
\mathrm{per}(A)=\sum_{t=0}^{\max s}(-2)^t
   \sum_\sigma \operatorname{sgn}(\sigma){s(\sigma)\choose t}w(\sigma).
$$
各置換に対する二項展開 $(1-2)^s$ を使う。$2^K=0$ の環では $t<K$ だけでよい。**Lean**。整数の符号を環に写すので、標数2でも定義が一意に定まる。stat_expansion、stat_truncated

辺の符号を $S_{ij}\in\{\pm1\}$、$B=A\circ S$、$\eta(C)=(-1)^{|C|-1}\prod_{i\to j\in C}S_{ij}$ とする。行から列へ向け、有向単純巡回は回転を同一視し、ループも1本と数える。悪い巡回は $\eta=-1$。積が零の項は消えるので、詰め込み数 $\nu(A,S)$ は非零成分の支持で測る。分解 $\sigma=\prod C$ の符号付き重みは $w(\sigma)\prod_C\eta(C)$。各因子で $1=\eta(C)+2[\eta(C)=-1]$ を掛けて開けば
$$
\mathrm{per}(A)=\sum_P2^{|P|}\Big(\prod_{C\in P} w_A(C)\Big)
                        \det B[V\setminus V(P)].
\tag{1}
$$
$P$ は頂点素な悪い巡回の集合。空の主小行列の行列式は1。固定した $P$ に対する延長は補集合上の置換と一対一であり、未選択の巡回が残す符号付き和がこの主小行列式になる。**Lean** の `CyclePacking.packing_pairs` が $(\sigma,P)$ の対について足した等式、`CyclePacking.principal_fiber` が任意の固定した $P$ の寄与を主小行列式にまとめる等式である。後者では選択した巡回をそのまま、残りを固定点にした置換を使う。3次ではまとめた形を具体的な多項式等式としても証明した。principal_fiber 符号をすべて $+1$ にすると悪い巡回はちょうど偶数長の巡回である。packing_pairs、eta_product・even_orbit、three_principal

(1) の $2^t$ を除いた第 $t$ 層を $E_t(A,S)$、置換内の悪い巡回数を $b_S(\sigma)$ と書く。
$$
E_t=(-1)^t\sum_\sigma {b_S(\sigma)\choose t}\operatorname{sgn}(\sigma)w_B(\sigma),\qquad E_0=\det B.
$$
選択した $t$ 本から $-1$ を外すことが係数の $(-1)^t$ に当たる。**精度と詰め込み**は同じ式を切る二つの理由である。法 $2^K$ では各 $t\ge K$ の係数が零、整数上では各 $t>\nu$ に対応する選択が空。両方使えるときは $t\le\min(K-1,\nu)$ で足りる。さらに非零の**完全な置換項**内での最大値を使える。制御しているのは層数で、1層の中の巡回数は大きくなりうる。**Lean**。signed_expansion、signed_truncated、det_center・support_expansion、precision_packing、one_layer

### 二つの層の間に残る符号と割り切れ

$S=+1$、$L_t$ を反転の符号付き層とする。整数として $(\mathrm{per}-\det)/2=\sum_{\sigma\text{ odd}}w(\sigma)$。第1層の整数値は既に統計量に依る。たとえば3文字の逆順置換を単独で残す置換行列では、反転が3、偶数巡回が1なので $-L_1=3,E_1=1$。法4に寄与する $2E_1$ と $-2L_1$ は一致する。法8で展開を比較して2で割ると、予測された符号のまま
$$
L_1+E_1\equiv 2(L_2-E_2)\pmod4.
$$
**Lean**。特定の行列について項を割る操作を、任意の可換環での2の除算と取り違えないよう、整除性として整数上で証明した。first_layer_congruence

余階数から来る整除性は、(1) の個別の項には見えない。偶数 $N\ge4$ の全1行列は有理余階数 $N-1$。Hamilton 巡回1本を選ぶと (1) のその項は2だが、全体は $N!$。この行列では余った頂点が2個以上ある主小行列式は零なので、$E_1=(N-1)!$ まで同じ重みの項が集まる。これは層内で割り切れが生じる全パラメータの例である。**文章**。全体についての既存の余階数定理は Lean。余階数定理

## 完全支持とゲートの支持

**完全支持の定理（Lean）**　全 $N\ge0$ について $\min_S\nu=\lfloor N/3\rfloor$。$T_{ij}=-S_{ij}$ とすれば悪い条件は $\prod_C T=+1$。任意の3頂点上の3本の2巡回と2本の3巡回を考える。各有向辺がこの5本に2回現れるので、5個の積が全部 $-1$ にはならない。三つ組を頂点素に並べれば下界。逆向きには対角と上三角の $S$ を $+1$、下三角を $-1$ に取る。全ループ・全2巡回が良いため、各悪い巡回は3頂点以上を使う。零因子のある環でも、これは非零成分で定義した支持の定理である。dense_lower、dense_upper

**ゲート還元の定理（Lean）**　全 $m,n\ge0$、任意の配線と整数表について、既存の `reductionMatrix` に列置換 $\pi$ と辺符号を選ぶと $2\nu\le v\le2m$。$v$ は2方向の後続置換の軌道数の和。この列置換は配線に合わせた、表の値に依存しない明示的な行列 `staged` に移す。置換前後の permanent は等しい。staged_reduction・staged_pack、reduction_pack、staged_columns、reduction_matrix_reordered

初期の選択器の余分な $v$ 行を最後の選択器の $v$ 列に対応させ、これらを帰還頂点とする。各セルでは入力の内側の行を外側の入力列に、出力の外側の行を内側の出力列に対応させる。中継点と通過点は自分自身に対応させる。セル内の高さを入力・中継・出力の順に1,2,3とし、セルを進むごとに3を足す。帰還頂点を消すと、非ループ辺はすべて高さを増やす。$T=-S$ を、ループおよび帰還頂点からの出発辺で $-1$、他で $+1$ とする。ループは良い。他の単純巡回は帰還頂点を訪れ、悪いなら訪問数が正の偶数。頂点素な各巡回が別々に2個以上を消費する。feedback_bound・セルの高さと閉じた行列の証明

**還元で生じる層間の打ち消し（Lean）。** 配線に沿った列順と符号を一度選べば、整数として $2^m X=\sum_{t=0}^{m}2^t E_t$。従って全 $0\le j\le m$ で $2^j\mid\sum_{t<j}2^tE_t$。これは各層を別々に割れるという主張より弱く、各精度で下の層の和に必要な整除性を与える。cell_layer_sum、lower_layers_dvd

**列順を固定する意味。** `circuit` 内の `closeOrder` は、別々の型の行と列を、等しい濃度だけから `Fintype.equivOfCardEq` で同一視する。最後の `equivFin` は両側共通なので問題は内側の列順にある。元の定義が選ぶ非計算的な特定の同一視で、列置換を全く許さない $\min_S\nu$ の値は未決。測定・上界の対象は上に明示した同一視である。元の閉じ方・元の番号付け

この区別で答えが変わる。セルの西入力行と北出力列が作る $n\times n$ ブロックは、$-UV$ の積を実際に足した後も、正確にもとの表 $R_{ab}$ になる。一つのセルの表が全非零なら、その行と列を対応させて主ブロックにする別の列順が存在する。この順序では**どの**符号でも $\nu\ge\lfloor n/3\rfloor$。従って同じ還元の全ての合法な列順に共通する $m$ だけの上界は、1セルの全1表で既に破れる。ゲート成分と別の列順・reduction_matrix_dense_order・dense_reordering

**配線に沿った順序での鋭さ（文章、下表で照合）。** 全 $m\ge1,n\ge1$ で、後続置換をともに恒等、全ての表を1とする。各セルの西0、北0、中継点 $(0,0,\{W_0,N_0\})$ を使う。西0・北0では出力から帰還頂点を経て入力に戻る私有の有向道を取る。この2本と中継点を縮めると、3頂点間の6方向がすべてある。特に、西から北の直接辺は1、北から西は $-UV$ で負の整数（北の入係数は1で、少なくとも指定の中継点から西へ出る）。3本の2巡回と2本の3巡回を元に戻すと、各接続辺は2回、私有道上の辺は4回現れる。従って5本のどれかがどの符号でも悪い。異なるセルは別の帰還頂点・通過点を使うため、これを $m$ 個詰められる。上界と合わせ、この族で $\min_S\nu=m$。

## 第1層はどこまでまとめられるか

**一般入力の厳密な還元（Lean）。** $d\ge2$、$A\in\mathbb Z^{d\times d}$、$H=\left(\begin{smallmatrix}0&A\\J_d&0\end{smallmatrix}\right)$、$J_d$ は全1とする。$F_H(y)=\sum_\sigma\operatorname{sgn}(\sigma)y^{e(\sigma)}w_H(\sigma)$ について
$$
F_H(y)=(-1)^d\,y(y-1)\cdots(y-d+1)\,\mathrm{per}(A),\quad
E_1(H,+)=-F'_H(1)=-(d-2)!\,\mathrm{per}(A).
$$
二つの側を交互に通るため、重みが非零の置換の全巡回が偶数長である。帰りの置換を走らせると、往路の選択ごとに巡回数の符号付き母関数が下降階乗になる。整数の第1層の評価を1回呼び、既知の階乗で正確に割ればよい。この還元は $0/1$ 入力も保つ。$A=J_d$ で $S=+$ なら $d$ 本の頂点素な2巡回があり、入力を $\nu\le1$ に限定した困難性はここからは出ない。block_interpolation、first_even_layer

**跡による式（文章・有限照合）。** $\mathbb Q[x_1,\ldots,x_N]/(x_i^2)$ で $X=\operatorname{diag}(x_i)$ と置くと
$$
H_{\rm bad}=-\tfrac12\{\log\det(I-XA)+\log\det(I+XB)\}
 =\sum_{\ell=1}^N\frac{\operatorname{tr}((XA)^\ell)+\operatorname{tr}((-XB)^\ell)}{2\ell},
\qquad
E_t=[x_V]\det(I+XB)\,H_{\rm bad}^t/t!.
$$
同じ頂点を2回使う歩道は零、単純巡回の始点 $\ell$ 通りは $1/\ell$ と相殺する。二つの跡の係数は $(1-\eta)/2$。$t!$ は選んだ巡回の順序を消し、行列式から残りの主小行列式が出る。$\nu\le1$ なら $H_{\rm bad}^2=0$。これで巡回のリストを作らずに第1層が求まる。平方零変数の最高係数を読む段が残るため、通常の係数環上の多項式サイズの行列式・Pfaffian を定数個評価するという予想は未決。一般入力の厳密な還元とこの制限クラスを区別する。有限の跡計算

**分母のない三色の式（Lean）。** $B=A\circ S$ とする。多項式 $\det(I+XB)^2\det(I-XA)$ の平方自由な最高係数を $Q_1$ と書く。展開すると、各巡回は最初の2色のどちらかで $\eta w$、最後の1色で $-w$ を寄与する。従って良い巡回には $w$、悪い巡回には $-3w$ が掛かる。$\det B$ では後者の係数は $-1$。どの非零項にも悪い巡回が高々1本なら、$2(-1)-(-3)=1$ により
$$
\mathrm{per}(A)=2\det B-[x_1\cdots x_N]\det(I+XB)^2\det(I-XA).
$$
整数上の `CyclePacking.one_top` がこの等式を証明する。`mixed_top` は任意個の整数行列に対し、各頂点がちょうど1色に入ることから行列式積の最高係数を置換の軌道ごとの色和へ変換する。`three_colors_top` は2色を $B$、1色を $-A$ とした特殊化である。mixed_top、three_colors_top、one_top

この形では巡回の列挙も有理係数の対数も要らない。3個の行列式は同じ変数を共有し、**積から1個の係数を抜く**費用が残る。

同様に $Q_j=[x_V]\det(I+XB)^{j+1}\det(I-XA)^j$ とすると、悪い巡回の係数は $-(2j+1)$ になる。従って $Q_j$ は $j$ の次数が高々 $d=\nu$ の多項式で、$Q_{-1}=\mathrm{per}(A)$。整数係数の有限差分公式は
$$
\mathrm{per}(A)=\sum_{j=0}^d(-1)^j{d+1\choose j+1}Q_j .
$$
右辺は非負整数冪の行列式積しか使わない。例えば単項式 $j^t$（$t\le d$）について $d+1$ 階差分が零になることを $j=-1$ で使えば係数が出る。任意の $d$ の外挿は文章、整数上の24例で照合。最高係数を部分集合の畳み込みで取る実装

**一層の中の項数（文章）。** 奇数 $h\ge1$ に対して、1頂点 $r$、各2頂点からなる $h$ 個の層、全頂点のループを置く。$r$ から第1層、隣り合う層間、最終層から $r$ への全ての辺を置く。全辺重み1、$S=+1$ とすると、非ループ巡回は全て長さ $h+1$ で $r$ を通る。従って $\nu=1$ で、$E_1$ にちょうど $2^h$ 個の非零項がある。未使用部分ではループだけが巡回を作るので各主小行列式は1。固定した符号について、$\nu$ 単独で項数を上から抑える関数は存在しない。この例の和自体は $2^h$ と直ちに計算できる。さらに帰還集合 $\{r\}$ に `feedback_bound` の符号を選び直せば、悪い巡回は0本になる。

**実数の辺符号を使う行列式は何個必要か。** 3次完全支持は $\min_S\nu=1$ だが、元の行列に $\pm1$ の辺符号だけを掛けた行列式の実線形結合で、全ての辺重みに通用する最小項数は **4**。3次の置換行列6個に代入すると、固定した符号づけの6個の応答の積は常に $-1$（各辺2回、奇置換3個）。3個の非零係数で結合すると、加重和が1になる2つの応答ベクトルは、等しいか2座標だけ異なる。1座標だけの差は係数の非零性、3座標の差は全成分の反転により排除される。各応答ベクトルの成分の積が一定なので、6個を掛けると $+1$ だが、列別に掛けると $(-1)^3=-1$。1項や2項なら一つの非零係数を分割して3項にできる。上界は上三角と対角を正にした $B$ と、辺 $p=(0,1)$ と $q=(1,2)$ の符号を反転した行列を使う。$2\,\mathrm{per}(A)=\det B+\det B^p+\det B^q-\det B^{pq}$。複素位相や補助頂点を許す方式、あるいは4以上の定数個での一般表示は未決の問いに含める。no_at_most_three、four_signed

## 一次文献との照合

以下の外部定理を計算量・先例の説明に使う。上の Lean の等式と詰め込み数の証明は Mathlib とこの木の定理だけに依る。

| 原文 | 対応する構造と適用範囲 |
|---|---|
| Vazirani–Yannakakis, *Pfaffian orientations, 0–1 permanents, and even cycles in directed graphs*, Lemmas 2.2–2.3 | 全頂点にループがある有向グラフで、覆いの偶数巡回数の偶奇が符号を与える。辺符号を選べる Pólya 問題との対応もある。任意の数値行列では、補集合上に覆いを持たない巡回や数値的な相殺があるので、単に permanent とある行列式の値が一致したことから $\nu=0$ は導けない。[原論文](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf) |
| Robertson–Seymour–Thomas, *Permanents, Pfaffian orientations, and even directed circuits* | Pfaffian 二部グラフの構造と認識、偶有向回路との多項式時間同値を扱う。ここでの $\nu=0$ は全巡回の符号が正であるための十分条件。対角の完全マッチングを固定して全ループを正に正規化すれば、各巡回は他をループで埋められ、全覆いが正となる条件と一致する。[原論文](https://annals.math.princeton.edu/1999/150-3/p05) |
| Björklund–Husfeldt–Kaski, *The Shortest Even Cycle Problem Is Tractable*, §2.3 式 (2.3)、Lemmas 2.1–2.2 | $2\operatorname{pcc}_{N-1}(A)=\mathrm{per}(A)-\det(A)$。右辺を得る環が標数4なら、整数の半差の偶奇が読める。論文は頂点ループを変数で重み付けして最短の偶有向巡回を検出する。本稿の $E_1\bmod 2$ と同じ符号の違いを捉える。[雑誌版](https://epubs.siam.org/doi/10.1137/22M1538260) |
| Giscard–Rochet–Wilson, *An Hopf algebra for counting simple cycles*, Lemma 3.1、Cor. 3.2、Remark 4.2、Example 4.1 | 誘導部分グラフの畳み込みで permanent と符号付き determinant が逆になり、畳み込みの対数が単純巡回を取り出す。式 (1) は、各単純巡回の重みを $\eta w+(1-\eta)w$ に分けたこの計算法の特殊化として説明できる。任意の辺符号で悪い巡回だけを印し、上限を $\nu(A,S)$ と明記した全く同じ式を、照合した本文では特定できなかった。新規性は未判定。[著者版](https://arxiv.org/pdf/1607.00902) |
| Fiorini–Joret–Weltge–Yuditsky, *Integer programs with bounded subdeterminants and two nonzeros per row*, Thms. 1–2 | 無向グラフの非符号付き辺頂点接続行列（単位行の追加も可）で、最大絶対小行列式が $2^{\operatorname{ocp}(G)}$ になる事実を Thm. 2 の直前で使う。Thm. 1 は各行高々2非零かつ全小行列式が定数で抑えられた整数計画、Thm. 2 は奇閉路詰め込み数を固定した最大重み安定集合の強多項式時間算法。本稿では行から列への有向辺を使い、悪い条件は $T=-S$ の辺積が正であること。無向の奇閉路の行列式因子2と、本稿で符号を反転させた差 $1-(-1)=2$ は区別される。例えば三角形を非巡回に向ければ無向の奇閉路は1個、悪い有向巡回は0個。[著者版](https://arxiv.org/pdf/2106.05947) |
| Norine, *Drawing 4-Pfaffian graphs on the torus*, Thm. 2.4 | 任意の3-Pfaffian グラフは1-Pfaffian。ここでの実係数と各向き付けは、二部グラフで元の行列の辺符号づけになる。上の3次の下界は既知の一般定理の特殊例で、Lean 証明は6個の代入で閉じる。[著者版](https://www.math.mcgill.ca/snorin/papers/4pfaf.pdf) |
| Lavi, *The Maximum of per(I−A) in Odd Order*, Prop. 3.1（Kim–Roush の展開を再証明） | 非負行確率行列 $A$ について、$\mathrm{per}(I-A)$ を、全ての巡回が偶数長の写像ごとに重みと $2^{\#\text{巡回}}$ を掛けた和とする。式 (1) に近い既知の特殊状況で、写像には巡回へ流入する木も含む。[著者版](https://arxiv.org/pdf/2608.08933) |
| Gorsky–Kawarabayashi–Kreutzer–Wiederrecht, *Packing even directed circuits quarter-integrally*, Thm. 1.1、Cor. 1.5 | 辺 $i\to j$ の $-S_{ij}$ が正なら一度だけ細分し、負なら元の長さ1のままにする。各新頂点は1本の辺だけが使うから、縮約と細分は悪い単純巡回と偶有向巡回の間で頂点素な詰め込みを保つ。細分の長さの偶奇、単純性、頂点素性の同値または保存を Lean で検証した。全ての細分後の巡回を縮約できることは、挿入した各頂点の入辺と出辺が各1本であることから従う（文章）。Thm. 1.1 は頂点の重複を4回まで許す詰め込みと横断集合との二択。本文は整数詰め込みに対する同じ二択の失敗も説明する。Cor. 1.5 は少数の辺の両端を除くと Pfaffian になる二部グラフの計数を扱う。$\nu=1$ だけを仮定した定数個の表示はこれらの系からは従わない。[著者版](https://arxiv.org/pdf/2311.16816) |
| Tesler, *Matchings in graphs on non-orientable surfaces*, 式 (22)、Remark 5.1 | 射影平面に埋め込んだグラフでは複素共役な二つの Pfaffian を用いられる。実重みでは一方の定数倍の実部で足りる。この結論の仮定は曲面への埋め込みである。$\nu\le1$ のみからその表示を導く部分は未決。[原論文](https://mathweb.ucsd.edu/~gptesler/matching_no3.pdf) |
| Curticapean–Xia, *Parameterizing the Permanent: Hardness for K8-minor-free graphs*, Thm. 1 | $K_8$ マイナーを持たない無向グラフで完全マッチング計数が #P-hard。頂点素な悪い**有向**巡回の個数についての仮定はない。この外部定理を $\nu\le1$ の困難性には用いていない。[著者版](https://arxiv.org/pdf/2108.12879) |

**外部定理を使う系。** 0/1 permanent の #P 困難性を仮定すれば、詰め込み数を制限しない 0/1 入力での整数 $E_1$ の正確な評価も #P-hard。上の1回の呼び出しと整数除算が還元であり、階乗のビット長も入力サイズの多項式である。[Valiant, The Complexity of Computing the Permanent, Thm. 1](https://www.math.cmu.edu/users/af1p/Teaching/MCC17/Papers/permanent.pdf)
