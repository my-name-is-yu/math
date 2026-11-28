# アフィン制限による AND 数の下界

## 補題

入力上のアフィン関数全体を $A$、目標出力に $A$ を加えた空間を $T$、ベクトル値関数 $F$ を計算する $r$ AND 回路の最終ワイヤ空間を $W$ とする。XOR と定数は無料なので $A\subseteq T\subseteq W$。入力へのアフィン代入 $\rho$ を施した先で、対応する空間を $A'$、$T'=A'+\rho(T)$、$W'=A'+\rho(W)$ とする。

$K\subseteq W$ が $A$ を含み、$\rho(K)\subseteq A'$ なら、

$$
r \ge \operatorname{MC}(F\circ\rho)+\dim(K/A).
$$

特に、$d=\dim(T/A)$、$d'=\dim(T'/A')$、
$D=W/T$、$\bar\rho:D\to W'/T'$ と置くと、

$$
r \ge \operatorname{MC}(F\circ\rho)+(d-d')+\dim\ker\bar\rho.
$$

したがって、$\operatorname{MC}(F\circ\rho)-d'$ は制限後にも残る余剰の次元の下界になる。$K$ を目標空間内で取るだけでも $\operatorname{MC}(F)\ge\operatorname{MC}(F\circ\rho)+d-d'$ を得る。たとえば $F=(\mathrm{Mul}_3,xy,zw)$ で $x,y,z,w$ が独立な新変数なら、$x=z=0$ の制限で $\mathrm{Mul}_3$ が残り、目標次元が2落ちる。下界は $6+2=8$ で、6 AND の Mul₃ 回路と2積で達成される。元の目標次元だけでは下界は7になる。

### 証明

代入は各 AND の積と XOR を保存する。元のゲート順に代入後の出力を検査し、アフィン関数と残した先行出力の線形結合で表せるものを削る。削除した出力の表現を後続の因子と最終出力に代入できるので、全ワイヤを同じ順序で再現できる。残した出力は $A'$ を法として独立で、$W'/A'$ を張る。よって制限後の回路はちょうど $\dim(W'/A')$ AND に圧縮できる。

$W/A\to W'/A'$ は全射で、核が $K/A$ を含む。一方、$\dim(W/A)\le r$。階数・退化次数の公式から第1式が従う。最大の $K$ を選ぶと、$K/A\to\ker\bar\rho$ は全射で、核は $T/A\to T'/A'$ の核である。実際、$\rho(w)$ が $T'$ に入れば、同じ非アフィン像を持つ $t\in T$ を足して $\rho(w+t)\in A'$ にできる。したがって $\dim(K/A)=(d-d')+\dim\ker\bar\rho$。高次ゲートを含む場合も、ワイヤを真のブール関数のまま代入するため同じ証明が通る。

## Mul₅ への適用

$P,Q$ を4項入力、$\alpha,\beta,\gamma,\delta$ を次数1以下の二進多項式とする。5項入力に

$$
 A=\alpha P+\beta Q,\qquad B=\gamma P+\delta Q
$$

を代入すると、

$$
 AB=\alpha\gamma P^2+\beta\delta Q^2+(\alpha\delta+\beta\gamma)PQ.
$$

$P^2,Q^2$ の各係数は元のビットについて線形なので、最初の二項は無料である。行列式が非零なら、固定多項式による乗算は係数空間上で単射であり、既知の線形左逆で $PQ$ の全7係数が戻る。制限後の目標次元は7、必要 AND 数は9。元の目標次元は9なので、どの非零行列式の制限についても

$$
 r\ge 11+\dim\ker(\bar\rho: W/T\to W'/T').
$$

したがって11 AND 回路の2次元の余剰は、各制限でともに独立なまま残る必要がある。これは二次余剰がいつ生まれたかにも依存しない。Mul₄ に同じ型の制限をかけると $7-5+\operatorname{MC}(\mathrm{Mul}_3)=8$ が得られ、仮想の8 AND 回路の余剰にも同じ単射条件が課される。 [Morse の Mul₄ 定理](https://arxiv.org/abs/2608.30238) · [固定ソースの `mc_mul_three`](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/UnrestrictedBooleanMul/N3.lean)

### 除外できる二次余剰

有理点 $	heta\in\{0,1,\infty\}$ で両入力の値を零にする制限を使うと、その点の値と一次ジェットで張られる4変数局所空間は2変数に縮む。その二次形式は、制限後の定数・線形項を除くと、残った二つのジェットの積の倍数。この積は Mul₄ の同じ点での評価であり、目標の中にある。よって、この局所空間で代表を持つ非零剰余を含んだ回路は少なくとも12 ANDを要する。

`verify_restrictions.py` は10変数空間の非零分解可能形式174,251個を2次元平面ごとに一度ずつ数え、目標剰余でまとめる。有効とは同じ剰余に属する二つの分解可能形式の差が三つの有理点評価の張る空間の外に出ること。得られた43個は4つの局所空間の個数 $11+11+11+10$ と一致した。両入力の有理点を独立に選んだ9制限では、171,900個の非零で分解可能な代表を持つ剰余のうち5,409個が消える。含まれる有効クラスは33個だった。

次数1以下の全256行列のうち、行列式が非零の192個を使うと、有効クラスのうち42個が少なくとも一つの制限で消える。同じ8,256件の所属判定を、制限後の256ビット真理値表のランクから独立に照合した。唯一残る有効クラスは上流の $P_*$ で、$uU,vV,(u+v)(U+V)$ の共通剰余。42/43の分母は有効クラスに限る。非有効のクラスは9制限で得た5,409個の集計に一部含まれる。高次ランク2・二次余剰0の分岐は残る。 [上流の有効クラス分類](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/UnrestrictedBooleanMul/N5/EffectiveClassification.lean) · [$P_*$ の上流座標](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/n5/verification/exploration/target_tight_suffix_probe.py)

### 実際に到達する2つのゲート

$p=t^2+t+1$ とし、$u+tv=A\pmod p$、$U+tV=B\pmod p$ とする。最初のゲートを $g_1=uV$、次のゲートを $g_2=(U+u+v)g_1$ とする。$g_1$ の二次余剰は非零で、$g_2$ には非零三次項がある。因子は入力の線形形式と直前の AND 出力だけなので、これは実際に到達する $(1,1)$ 履歴である。

$A=P+tQ,\ B=(t+1)P+Q$ では行列式が $p$ で、$(t+1)A\equiv B\pmod p$ となる。よって $U=u+v,\ V=u$、$g_1=u^2=u$、$g_2=0$ である。二つの独立な余剰が同時に消えるので、この2ゲートを含む回路で Mul₅ を完了するには少なくとも13 ANDを要する。特に $g_1$ のクラスは対角型に限った9制限のどれでも消えない。

上流の `PROOF_REPAIR.md` の履歴では、$g+h=a_0a_2+a_2b_0+a_0b_2$ も同様に $a_0=b_0=0$ で消える。$g+h\notin T$ は512平行移動のランク計算で確認済みなので、あの5ゲートの履歴を含む11 AND回路も排除できる。この例では高次方向が二次余剰より先に生まれる。 [上流修復記録](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/n5/PROOF_REPAIR.md)

### 残った P* の固定履歴

別の実際の2ゲート履歴 $d=uU,\ h=a_1d$ では、両余剰が192行列の全アフィン平行移動で独立に残った。各線形像は次元8で、10次元空間内の4剰余類を検査したので、計768個のアフィン制限である。この履歴には制限行列の範囲を広げるか、別の不変量が要る。

そこで高次ワイヤ $h$ を保持し、$d,vV,(u+v)(U+V)$ と3つの有理点評価から得る二次容量を先に与える。そのワイヤ空間 $W_0$ は次元18で、目標との共有次元はアフィン項を除いて5である。目標を足した最終候補空間 $S=W_0+T$ は次元22。各左因子 $p\in W_0$ について、$q\mapsto pq$ の像を $W_0$ と $S$ でそれぞれ割ったランクを比較した。ランクの差が正なら、余剰を増やさず目標ランクを増やす積がある。定数1をどちらかの因子に足しても差分は既存ワイヤなので、左因子は定数を除いた131,072個の代表で尽くせる。右因子に対しては線形性を使い、各基底積を計算した。

上流の目標剰余を個別に判定する探索と、`verify_pstar_suffix.py` の二つの像のランクを比較する独立な実装はともに、最初の目標獲得が0件と判定した。すでに2余剰を使った11 AND回路の全後続ゲートは $S$ 内にある。$W_0$ の中の因子から生まれ、かつ $S$ に入る積はすべて $W_0$ に残るので、元の2ゲートから出発した履歴にも帰納的にこの閉塞が及ぶ。この判定は固定された $h$ を使う。$P_*$ 上の別の高次生まれ方は残る。 [上流の固定状態探索](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/n5/verification/exploration/target_tight_suffix_probe.py)

## 先行研究との照合

Boyar–Find の Theorem 3 は選んだ AND 出力の部分和が作る符号から得る下界で、同論文 §4 はその一般 XOR–AND 回路への拡張を問題にしている。本補題では入力制限と制限先の既知下界を用いる。Find–Peralta が整理した Kaminski 型の符号下界は二次回路を対象とする。Morse の N4 証明と N5 の修復記録で使う余剰勘定とは、同じ最終ワイヤ空間を入力制限で比較する点が異なる。線形代入と冗長ゲート削除は既知の手法であり、今回検証したのは制限後の余剰核を含む下界とその Mul₅ への適用である。 [Boyar–Find, DOI](https://doi.org/10.1016/j.tcs.2018.02.023) · [著者版 §4](https://arxiv.org/abs/1407.6169) · [Find–Peralta §5](https://pmc.ncbi.nlm.nih.gov/articles/PMC6774206/) · [Morse](https://arxiv.org/abs/2608.30238)
