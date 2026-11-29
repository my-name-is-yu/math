# F₂ 上の全多項式積の双線形ランク

`Pₙ` は次数がそれぞれ `n−1` 以下の二つの多項式から、積の係数 `2n−1` 個をすべて返す写像。各積で左右の線形形式を独立に選べる。2026年11月29日に原文で照合した結果を示す。

| 項数 | Wang v11 の一般ランク（下界〜上界） | 本リポジトリ | 比較結果 |
|---:|---:|---:|---|
| 2 | 3 | — | 既知の最適値 |
| 3 | 6 | — | 既知の最適値 |
| 4 | 9 | — | 既知の最適値 |
| 5 | 13 | 13 | 既知の最適値を再現 |
| 6 | 16〜17 | 17 | 下界を1上げ、既知の構成と一致 |
| 7 | 19〜22 | 21〜22 | 下界を2上げた。21積の存在は未決 |
| 8 | 21〜26 | 23〜26 | 7項からの制限で下界を2上げた |

比較の基準は Chengu Wang, *Automated Lower Bounds for Bilinear Complexity over Finite Fields*（arXiv 最新版 v11、2026年8月29日）。Theorem 2 の **full** の行が下界16・19・21を明記し、Appendix A, Table 4 が同じ全積の上界17・22・26を挙げる。2025年の Chen–Kauers 以降の文献も全積と項数を特定して検索した。確認できた一次文献に表の今回値に達する一般下界の証明はなかった。優先権の比較はこの調査範囲に限る。[Wang v11, Theorem 2 と Table 4](https://arxiv.org/html/2603.07280v11) · [版の履歴](https://arxiv.org/abs/2603.07280)

- Barbulescu–Detrey–Estibals–Zimmermann（2012）§5 Table 1 は5×5で非零の階数1行列 `31²=961` 個を許し、13積の最適性を示す。6×6の一般の場合は `63²=3969` 個を許して14積を排除した。6×6の17積と7×7の22積の行はそれぞれ63・127個の対称な生成元を使う。8項に関する行は8×2と8×3である。[BDEZ, §5, Table 1（著者原稿）](https://citeseerx.ist.psu.edu/document?doi=79c498ea14c6936af109834302753d92065cabcc&repid=rep1&type=pdf)
- Covanov（2019）は Theorem 27 で軌道を用いる列挙アルゴリズムの完全性を証明した。§7 Table 3 に載る多項式の数値は `ShortProduct`（法 `xⁿ`）と `CirculantProduct`（法 `xⁿ−1`）のもの。6〜8項の全積の一般下界はこの表から得られない。[Covanov, Theorem 27 と Table 3](https://arxiv.org/pdf/1705.07728v3)
- Çalık らは §4.1 で6項について対称な生成元で16積の解を発見できなかったと報告し、§4.2 で7項について対称な21積の解を排除している。一般の6項17・7項22について原文は予想と述べる。§4.3 には8項26積の構成がある。Fan–Hasan は Table I で同じ上界を CRT から与えている。[Çalık ら, §§4.1–4.3](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Fan–Hasan, Table I](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf)
- Chen–Kauers（2025）§5 の表で行・列は入力の**次数**を表す。二進体の対角欄の次数5・6・7には、探索で得た長さ17・22・26の分解が載る。これらは構成による上界である。[Chen–Kauers, §5, p. 6](https://arxiv.org/pdf/2502.06264v1)

### Find–Peralta の二つの版

旧稿 Table 3 は6項17、7項20を下界に挙げた。しかし直前で述べた符号の必要条件の適用範囲は、入力が `n` 項、符号の次元が `d` のとき `n ≤ d < 2n` である。同表の `(長さ, 次元, 距離)` は順に `(16,3,9)` と `(19,5,9)` で、`3 < 6`、`5 < 7` といずれも範囲外になる。刊行版 §5 Table 4 の対応する下界は15と18で、本文も両方を未決としている。したがって「6項17」の数値には先行する記載があり、今回比較するのはこの一般下界の**証明**である。[旧稿 §5, Table 3](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=920783) · [刊行版 §5, Table 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC6774206/)

## 線形項の比較

Çalık–Dworkin–Dykas–Peralta の Fig. 2 は、左右の入力変換にそれぞれ `m·s(T)` 個、ブロック境界が重なる位置に `(m−1)·s(E)` 個、残る位置に `s(R)` 個の XOR を使う。各線形回路で一度計算した信号は再利用できる。論文の §1 は定数 1 を含む基底を許し、Lean の回路には定数入力がない。掲載した外側の回路は定数を使わず、定数を許す乗算回路も子として接続できるので、構成による上界をこの数え方で比較できる。二つの回路クラスで最小値が一致することは使っていない。[Çalık ら §1・Fig. 2・§4–5](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Find–Peralta §4.2 式 (8)](https://pmc.ncbi.nlm.nih.gov/articles/PMC6774206/) · [Lean の回路モデル](BlockCircuit.lean)

| 分割 | 子乗算の個数 | Çalık らの線形項 | 同じ係数表での今回の線形項 |
|---:|---:|---:|---:|
| 6 | 17 | `83m−26` | `80m−25` |
| 7 | 22 | `106m−31` | `101m−29` |
| 8 | 26 | `147m−40` | `133m−34` |

別の26積構成（三次ジェット CRT）では `s(T)=24, s(E)=85, s(R)=49` となり、線形項は `133m−36`。既報の8分割と比べ、子乗算の個数を保って `14m−4` ゲート少ない。Chen–Kauers の2025年の原稿 §5 は二元体上の次数 (7,7) に26積を報告するが、その表には XOR 数やブロック境界を含む線形項は掲載されていない。2026年11月29日までに確認した下記の原著と NIST の公開結果では、上表を上回る同じ積数の再帰は見つからなかった。線形項の最適性は未決である。[今回の回路一覧](LINEAR.md) · [Chen–Kauers §5](https://arxiv.org/html/2502.06264v1#S5) · [NIST の公開結果](https://csrc.nist.gov/projects/circuit-complexity)

## 具体的なゲート数の出典

表の各値は、二つの `n` ビット入力から全積の `2n−1` ビットを計算する回路の上界である。

| 資料 | 96項 | 128項 |
|---|---:|---:|
| [Bernstein のゲート数表](https://binary.cr.yp.to/m.html) | 7,132 | 11,486 |
| [Cenk–Hasan, Table 2 列 B](https://eprint.iacr.org/2015/094.pdf) | 7,112 | 11,466 |
| [Li ら §4, Figure 2](https://homepage.iis.sinica.edu.tw/papers/byyang/21820-F.pdf) | — | 11,556 |
| [De Piccoli–Visconti–Rizzo, Table 2](https://eprint.iacr.org/2018/091.pdf) | 6,993 | 11,280 |
| [Çalık ら, Table 2（28〜99項）](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) | 7,106 | — |
| [Jain, 2026年10月の原稿 §4.3](https://github.com/Swapnil-jain/gf2m-circuits/blob/9daf883e529ab4b9c80c66632683b403f0c69e89/papers/Jain_GF2m_multipliers_2026.pdf) | — | 11,464 |
| [今回の合成回路](verify_published_blocks.py) | **6,942** | **11,166** |

今回の回路は掲載した比較値の最小値からそれぞれ51、114ゲートを削減する。子回路は Find–Peralta の12項207ゲートと16項349ゲートで、どちらも式 `26·M(m)+133m−36` の8分割を一度適用した。検証器は公式アーカイブの SHA-256 `b2b6047cc6e191eac58be51284a1dd8b1954a277d4d76884925f89e3c5f3cf1c` を照合し、`s_12_m_6.opt.rem` と `s_16_m_6.opt.rem` を読み取る。配布ページと同梱 README には当該アーカイブのライセンス表記を確認できなかった。再現時に配布元から取得する。[NIST の論文・配布元案内](https://csrc.nist.gov/pubs/journal/2019/04/better-circuits-for-binary-polynomial-multiplicati/final) · [著者の配布ページ](https://www.cs.yale.edu/homes/peralta/CircuitStuff/CMT.html)

512サイズの比較では同じ基本回路と再帰を両側で使う。「107サイズ中61で改善」の分母は保存した比較表に値があるサイズに限る。たとえば89項について、保存表は Find–Peralta 経由で Cenk–Hasan の 6,576 を収録しているが、原著 Table 2 のゲート数優先の列 B は 6,388、対数遅延を課す列 D は 6,576 である。96項と128項では B と D が一致する。Li ら Figure 2 の256・512項にはそれぞれ29,005・68,446を収録した。全サイズにわたる既報最良値の更新件数や、全回路中の最小ゲート数は未確定である。[保存した比較表](published_gates.csv) · [同一条件での比較結果](gates_to_512.csv) · [Cenk–Hasan §5・Table 2](https://eprint.iacr.org/2015/094.pdf) · [Li ら Figure 2](https://homepage.iis.sinica.edu.tw/papers/byyang/21820-F.pdf)

## 今回の下界で使用した先行研究

6項では Wang の固定した証明書が与える各入力部分空間の下界を使う。全空間の16だけでは最適性に届かない。本リポジトリは制限で消せる積の数から片側の形式を列挙し、残る可能性を出力係数で排除する。片側の部分空間ごとの容量から列挙を絞る手法については、Wang が行列積に適用した D’Ambrosio の方法との関係を参照されたい。[Wang の多項式積の証明書](https://github.com/wcgbg/tensor-rank-lower-bound/tree/9db3d215267932ba3e8801a10655a2d538ed13d8) · [Wang の行列積への適用](https://arxiv.org/abs/2609.06725v2) · [6項の排除](RANK.md#exact-rank-17)

7項の20積排除は、6×7の制限と、片側の17個の未固定形式の対和を使う。8項では異なる二つの評価点を使い、7項への制限で少なくとも2積を消す。7項の下界21を代入すると8項は少なくとも23積を要する。[7項の排除と8項への帰結](RANK.md#excluding-twenty-products-by-pair-sums)

個別の CRT 構成や指定された部分空間についての排除は、それぞれの検証範囲の中で扱う。例えば Wang の Theorem 2 の巡回積は `F₂[x]/(x⁷−1) ≅ F₂ × F₈ × F₈` 上でランク13以上である。もし二つの三次体の積が11積以下で計算できれば、一次成分の1積を加えて矛盾する。全積の数値との関係はこのように個別の帰着を通じて判断する。[Wang, Theorem 2](https://arxiv.org/html/2603.07280v11) · [固定残差の範囲](RESIDUALS.md) · [空間外の積に関する結果](OUTSIDE_PAIRS.md) · [21積の特定プロファイル](PROFILE_CUTS.md)
