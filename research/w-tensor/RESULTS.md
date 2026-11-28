# W テンソルの通常ランク

## 2026-11-28 23:04 JST · 起点

専用ワークツリーを /workspace/math-w-tensor-rank に作成した。ブランチは research/w-tensor-rank、取得直後の origin/main の起点は 2227d8886a376295d6ea09ee07c03bb14f51443a。既存の専用ワークツリーと RESEARCH_PLAN.md は作業環境で見つからなかった。

対象の係数体は複素数。$W^{\otimes2}$ は6モード、$U=I_2\otimes W^{\otimes2}$ は8モード、$W^{\otimes3}$ は9モード。各モードを分けた通常ランクを扱う。

## 2026-11-28 23:20 JST · 成分検算、下界、残る方向

- $F(s^2)=W+s^2B$ を $s=1,3/5,4/5$ で2項に展開し、$W^{\otimes2}$ の8項・64成分と $U$ の16項・256成分を有理数で照合した。次に Chen–Friedland の式 (17) で $B_i=e_1\otimes e_1\otimes e_0,\ y=2,\ z=3$ を選び、20項・512成分をすべて照合した。この $B_i$ を選ぶと $W+tB_i$ の2項が有理数で書ける。[Chen–Friedland, 定理11と式 (17)](https://arxiv.org/pdf/1708.08578#page=8)
- 補題15の行列式、指定した項を消す余因子汎関数、分解からその項を除く操作を Lean 4.19.0 で検査した。[縮約の証明](CONTRACTIONS.md) · [Lean](Contraction.lean)
- 二通りの縮約に共通する積ベクトルの張る空間を比較し、8モードで $R(I_k\otimes W\otimes W)\ge7k+1$ を証明した。任意の別モードのテンソル $S$ に階数 $k$ の二分割平坦化があれば、$R(S\otimes W_d\otimes W_e)\ge7k+d+e-5$（$d,e\ge3$）。証明中の行列ペンシルの下界には公刊定理からの導出と独立した線形代数の証明を記載した。2種類の平坦化とペンシルの座標は小さい $k$ で厳密演算による照合も行った。[下界と先行研究の比較](LOWER_BOUND.md)
- 確定範囲は $R(W^{\otimes2})=8$、$15\le R(U)\le16$、$16\le R(W^{\otimes3})\le20$。最後の下界は縮約でも再現でき、先行研究の既知下界と一致する。上界20は Canino–Casarotti–Santarsiero の定理1.1にも一致する。[Chen–Friedland](https://arxiv.org/pdf/1708.08578) · [Canino–Casarotti–Santarsiero](https://arxiv.org/abs/2512.05828)
- 15項でどちらかの $I_2$ モードが2方向の場合、および $3\times3$ は排除した。$3\times4$ の必要条件を満たす項数表は1個、$4\times4$ では971個が残る。5方向以上を含む場合も残る。列挙は整数の方向別項数に関するもので、係数は走査していない。[方向と共有構造の証明](DIRECTIONS.md)

次に試す方針は、$3\times4$ の唯一の表で重なる8項分解について、$W$ 側の二つのモードが共有する接平面の方程式と、ゼロ縮約から得た6項関係を同時に課すこと。$4\times4$ では共通の8項支持が多い表から同じ条件を適用する。一般下界の証明が別のテンソル族にも適用できるため、今回の停止条件はこの下界で満たした。$R(U)=15$ と $R(U)=16$ の判定は残る。

### 再実行

専用ワークツリーのルートで実行する。Python は標準ライブラリのみ、Lean は 4.19.0 の標準配布のみを使う。

```sh
python3 research/w-tensor/verify_decompositions.py
lean research/w-tensor/Contraction.lean
python3 research/w-tensor/verify_cuts.py
python3 research/w-tensor/count_directions.py
```

## 2026-11-28 23:42 JST · 通常ランクの確定

**複素数上で、8モードの $R(I_2\otimes W\otimes W)=16$、9モードの $R(W^{\otimes3})=20$。** 各モードを分けたまま一般に
$$
R\!\left(I_k\otimes\bigotimes_{i=1}^m W_{d_i}\right)
=k\,2^{m-1}\!\left(2+\sum_{i=1}^m(d_i-2)\right)
\qquad(k,m\ge1,\ d_i\ge2)
$$
を得た。上界には円分体上の明示分解も付けた。[一般公式と証明](EXACT_RANK.md)

### 文献と適用範囲

Chen–Friedland の補題15は、指定項を消しつつ可逆な行列に縮約できることを使う。今回の $R(U)=16$ を代入すると $R(W^{\otimes3})\ge17$。定理10の $R(W\otimes W)\ge8$ は、7項を仮定し、二つの $W$ で同じ項を選んで別々に縮約したとき、共通の6個の積ベクトルが独立かつ従属になることを使う。Open Problems 16(3) が今回の8モードの問題を明記している。[Chen–Friedland](https://arxiv.org/pdf/1708.08578)

2025年の Canino–Casarotti–Santarsiero により一般の上界が得られる。2026年の Behr は二つの $W_d$ の部分対称ランクについて非平衡次数のアポラリティを使う。Zhu–Nie の2026年11月の原稿は部分対称ランクをモーメント行列で決定する。今回使った変更は、別のモードに左・右の評価関数を置き、各段で既知のモーメントを元の変数に関して多重線形に保つこと。$I_k$ の階数1因子は行列値の重みとして残す。[Canino–Casarotti–Santarsiero](https://arxiv.org/abs/2512.05828) · [Behr](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/behr-tr29-2026-09-13/manuscript/TR29_two_factor_rank.pdf) · [Zhu–Nie](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

### 厳密に検証した分解と補題

8・16・20項分解の64・256・512成分を再確認した。一般公式の下界では、仮想分解の各項が左右の評価行列に階数1の寄与をする。多重線形モーメントが非対角ブロックを消し、有理関数の逆変数をゼロに特殊化すると、対角ブロックの行列式が非零と分かる。小さい段階では $R(W)=3$、$R(I_2\otimes W)=6$、$R(I_2\otimes I_2\otimes W)=12$ を再現した。第1段には行列汎関数と Lovitz–Petrov の分割定理による別証明、第2段には行列ペンシルによる別証明がある。[行列汎関数の小さい例](MATRIX_FUNCTIONALS.md)

一般化の鋭さは、$k=3$ の二乗で24、$k=2,(d_1,d_2)=(2,4)$ で16、$k=1,(d_1,d_2)=(4,5)$ で14などを厳密行列計算と円分体の成分検査で確認した。一般の下界自体は任意の体に通用する。別の厳密検算で $\mathbb F_3,\mathbb F_5$ 上の $U$ の16項と、$\mathbb F_5$ 上の $W^{\otimes3}$ の20項を確認した。どちらの複素数テンソルも境界ランクは8。数値最適化の残差からのランク判定は使っていない。

### 方向の例外配置

$3\times4$ の唯一の項数表は排除した。三つのゼロ縮約の6項支持がそれぞれ二つの $e_0$ モードを固定する。三組は互いに素で、残る組み方は「両方の $W$ にまたがる組が三つ」か「またがる組が一つ」。どちらも、ある係数の行列 $I_2$ を1項で表すことになり矛盾する。

同じ零関係の検査を既存の $4\times4$ の971表に適用し、79表を排除した。残り892表および5方向以上の配置は、方向表を拡張せず一般の下界で排除した。通常ランクの判定には残る配置がない。[零支持の解析](ZERO_SUPPORTS.md)

### 再実行

先の四つのコマンドに加え、専用ワークツリーのルートで次を実行する。

```sh
python3 -B research/w-tensor/check_zero_supports.py
python3 -B research/w-tensor/verify_moments.py
```

### 次に独立に検証できる点

本題への補題15の転送と、一般の $I_k,W_d$ での上界との一致を確認した。Lean の範囲は縮約の座標計算・項消去・比較の算術。一般公式を機械検証する次の単位は、有理関数体上で対角ブロックを特殊化して非退化を示す補題。

## 2026-11-29 00:07 JST · A の再査読と B の試算

- **A は通過。** 下界の四箇所を再導出し、独立実装で別の厳密8・16・20項分解とランダムな有理分割を照合した。任意のランダムテンソルの対照実験では非対角が消えず、階数予算は保たれた。既知のランク7 Kronecker 平方でも、多重線形モーメントを誤って個別座標の積で代用すると非対角が非零となった。重大な誤りは見つからず、文献の適用範囲に軽微な補足が一件ある。[監査報告](AUDIT.md)
- **B は Dicke とモード統合を優先。** 二値 Dicke 積の複素通常ランクと部分対称ランクの一致を一般に証明した。試験は4モード $D_{4,2}$ が3、7モード $D_{4,2}\otimes W_3$ が9、8モード $D_{5,2}\otimes W_3$ が11。二つの $W$ の203分割を分類し、6モードの $W\otimes(W\boxtimes W)$ に17–20の範囲を得た。旧来の4・5モード値8には先行記載がある。[Dicke](DICKE.md) · [統合](GROUPED.md)
- **別の試算。** 係数体 $\mathbb Q,\mathbb R$ で一般の分離 $W_d$ 積の公式を達成する補間を得た。$\mathbb F_2$ の6モード二乗は9、8モードの補助問題は18。九モード三乗は23–27。複素6モードの $\mathrm{MM}_2\otimes W_3$ は19–21。最小分解には連続する非同値な8項構成がある。Lean では行列式の特殊化に着手した。[係数体](FIELDS.md) · [方法](METHOD.md) · [全候補の判定と順位](PROBES.md)

追加の再実行コマンド。Python の記号検算には SymPy 1.14.0、有限体の全探索には C++20 を使った。Lean は 4.19.0 の標準配布を使う。

```sh
python3 -B research/w-tensor/audit_equations.py
python3 -B research/w-tensor/check_grouped.py
python3 -B research/w-tensor/dicke_audit.py
python3 -B research/w-tensor/rational_w_upper.py
python3 -B research/w-tensor/field_and_koszul_audit.py
python3 -B research/w-tensor/check_mm_w_koszul.py
python3 -B research/w-tensor/followup_examples.py
c++ -O3 -std=c++20 -Wall -Wextra -Werror research/w-tensor/f2_w_pair_exhaustive.cc -o /tmp/w-tensor-f2-exhaustive
/tmp/w-tensor-f2-exhaustive
lean research/w-tensor/Specialization.lean
```

次は、混合三乗の共有ヒンジに対して消せる項数を増やせるかを調べ、別に19項以下の構成を試す。Dicke では最高重みを固定した低次数摂動の積で、一般下界と同じ項数の上界がどこまで成り立つかが残る。

## 2026-11-29 00:58 JST · 具体例のカーネル検証

- 3・5・6・8・9モードの $W_3$、$I_2\otimes W_3$、$W_3^{\otimes2}$、$I_2\otimes W_3^{\otimes2}$、$W_3^{\otimes3}$ について、分離した通常ランクの下界 $3,6,8,16,20$ を Lean 4.19.0 で検査した。任意の体で成立する。標数0の後三例は、有理数の上界を係数ごとの恒等式で証明し、等式まで検査した。[検証水準と定理名](CLAIMS.md)
- 有理関数体への直接実装を避け、ヒンジを斉次座標で扱った。分母を払った追加ブロックの行列式が非零となる特殊化を示し、すべての分母と行列式が同時に非零となるパラメータを選んだ。有限体の下界は無限拡大体への分解の移送から従う。[Lean の行列証明](lean/MomentCertificate.lean) · [係数体の移送](lean/FieldExtension.lean)
- Dicke・統合・有限体の新規査読で重大な誤りは見つからなかった。有限体の全探索では、独立した RREF 検査器が158個の最小値を再現した。Dicke 一般公式と統合一般定理は P のまま記録した。[査読報告](FRESH_REVIEW.md)

再実行は専用ワークツリーのルートで `./verify`。次に、反復根の型を変えた五次形式の積と、統合後に単独ヒンジが失われる場合を調べる。

## 2026-11-29 01:14 JST · 拡張の試算と検査表

- 複素数上、7・8モードの四次・五次二元形式と $W_3$ の積を、最小アポラー関係の根の型で分類した。五次で最小三次関係が重根を持つ二つの型は通常・部分対称ランク11（P）。各型の代表例の11項・256成分と Gram ブロック $(6,2,3)$ は独立に検査した（C）。大きい次数で複数の非被約因子を持つ積が残る。次は支点を根の成分ごとに分けられるかを調べる。[証明と係数表](BINARY_QUINTICS.md)
- 9スロットの21,147分割を162軌道、70圧縮型にした（C）。51型は値が一致し、19型は区間が残る（P）。六モードの混合三乗は17–20。二項を一度に消せる十分条件を得たが、任意分解が満たすかは未決。三モードの平方では単一の投影ヒンジで境界ランク4を超える下界6を再現し、既知7の分解で $(4,2)$ を検査した。[統合表と下界](CUBE_GROUPING.md)
- $\mathbb F_3,\mathbb F_4$ の6・8モードは8と16。9モードは $\mathbb F_4$ では20、$\mathbb F_3$ では20–21。下界 L と係数表 C をつないだ範囲。$\mathbb F_3$ の21項は標数3の恒等式から得た。20項の判定には、少数の射影方向を使う分解の等号条件を調べる。[有限体の構成](FIELDS.md)

再実行は `./verify`。個別コマンド、所要時間、各結果の水準は [CLAIMS.md](CLAIMS.md)。

## 2026-11-29 01:31 JST · 二元形式の一般下界

複素数上で全モードを分け、各因子の最小アポラー関係から作るコンパニオン行列を用いて、任意の二元形式積の下界を得た（P）。重根のある各ブロックのヒンジが1個の場合、同じ項数の部分対称分解も構成できる。二つの二重根を持つ七次形式と $W_3$ の10モード積は、14項・1,024成分と Gram ブロック $(8,2,4)$ を確認した（C）。ヒンジを2個残す11モードの八次例は16–18。18項・2,048成分と Gram ブロック $(8,2,2,4)$ を確認した（C）。残る問題は、ヒンジが複数ある非被約因子で下界を達成できる条件。[証明、係数表、既知結果との関係](BINARY_FORMS.md)

専用ワークツリーのルートから `python3 -B research/w-tensor/check_binary_forms.py`、全検証は `./verify`。

### 01:33 JST · 八次例で上界を改善

二つの二重根を持つ $W_8+D_{8,7}$ と $W_3$ の11モード積にも16項の部分対称分解を得た。二つの8乗の差 $P$ を使い、$F+tP$ を一般に4項に落とせる。$\mathbb Q(\sqrt7)$ 上で16項・2,048成分と Gram ブロック $(8,2,2,4)$ を検査した（C）。複素数上の通常ランク下界16は書面証明（P）。任意の二元形式積については、同じ個数の項に落とすペンシルが存在する場合に一致する。複数ヒンジでその条件を満たさない場合が残る。[改善した構成](BINARY_FORMS.md)
