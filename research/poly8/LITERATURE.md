# F₂ 上の全多項式積の双線形ランク

`Pₙ` は次数がともに `n−1` 以下の2多項式の全積。左右の入力線形形式を独立に選べる場合の下界と上界を示す。法による剰余積、左右同一に限定した最適値、任意のAND回路のゲート数は別の量である。

| 項数 | 一般双線形ランクの下界 | 上界 |
|---:|---:|---:|
| 2 | 3 | 3 |
| 3 | 6 | 6 |
| 4 | 9 | 9 |
| 5 | 13 | 13 |
| 6 | 16 | 17 |
| 7 | 19 | 22 |
| 8 | 21 | 26 |

表の下界と上界は Wang の Theorem 2 および Appendix A Table 4 と照合した。8項の上界26は Fan–Hasan の CRT 構成と NIST §4.3 にもある。Chen–Kauers §5 はフリップグラフで次数 `(7,7)` に26積を見つけている。[Wang](https://borowiecki.dev/pdf/2603.07280) · [Fan–Hasan](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf) · [NIST](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Chen–Kauers](https://arxiv.org/abs/2502.06264)

- Barbulescu–Detrey–Estibals–Zimmermann（2012）§5 Table 1 は5項13積の最適性を全階数1行列を使う探索で証明した。6×6では14積を除外し、17積の行に左右同一を示す `(Sym.)` が付く。7×7の22積の行も `(Sym.)`。同表の8項の行は8×2と8×3である。§5 と §6 は全階数1生成元での探索が大きくなる場合の制約と計算量を説明している。[BDEZ §5–6](https://citeseerx.ist.psu.edu/document?doi=79c498ea14c6936af109834302753d92065cabcc&repid=rep1&type=pdf)
- Covanov（2019）の Theorem 27 は一般の双線形写像に対して対称性を使う網羅アルゴリズムの正しさを示す。§7 Table 3 の多項式の行は切断積や巡回積であり、結論は `ShortProduct6` 以上に必要な部分空間の軌道データの計算・保存を課題として挙げる。この論文には全積の6・7・8項に対する新しい最適値は報告されていない。[Covanov §7–8](https://arxiv.org/abs/1705.07728)
- NIST §4.2 は左右同一の7項21積を排除している。一般の7項に対して制限で利用できる下界は、今回の照合では19。従って8項25積の両入力を任意の対応する7項空間へ制限した場合、消える積の上限は一般に6、左右同一の構成の制限でも左右同一が保たれる場合は3になる。[NIST §4.2](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Wang Theorem 2](https://borowiecki.dev/pdf/2603.07280)

## 線形項の比較

8ブロックの既報の式は NIST §4.3 の `M(8m) ≤ 26M(m)+147m−40`。同じ26積に対する今回の線形回路の係数と検証方法は [LINEAR.md](LINEAR.md) に記載した。Chen–Kauers §5 の表は積数を報告している。照合した一次文献では今回と同じ8ブロック線形項を確認できなかった。[NIST §4.3](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Chen–Kauers §5](https://arxiv.org/abs/2502.06264)
