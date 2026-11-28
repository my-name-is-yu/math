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
