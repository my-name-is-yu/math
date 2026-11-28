# F₂ 上の全多項式積の双線形ランク

`Pₙ` は次数がともに `n−1` 以下の2多項式の全積。次表は今回の計算に先立って一次文献で確認した、左右独立の場合の下界と上界。今回検証した値は末尾に示す。法による剰余積、左右同一に限定した最適値、任意のAND回路のゲート数は別の量である。

| 項数 | 一般双線形ランクの下界 | 上界 |
|---:|---:|---:|
| 2 | 3 | 3 |
| 3 | 6 | 6 |
| 4 | 9 | 9 |
| 5 | 13 | 13 |
| 6 | 16 | 17 |
| 7 | 19 | 22 |
| 8 | 21 | 26 |

表の下界と上界は Wang の Theorem 2 および Appendix A Table 4 と照合した。8項の上界26は Fan–Hasan の CRT 構成と NIST §4.3 にもある。Chen–Kauers §5 はフリップグラフで次数 `(7,7)` に26積を見つけている。[Wang](https://arxiv.org/abs/2603.07280v11) · [Fan–Hasan](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf) · [NIST](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Chen–Kauers](https://arxiv.org/abs/2502.06264v1)

- Barbulescu–Detrey–Estibals–Zimmermann（2012）§5 Table 1 は5項13積の最適性を全階数1行列を使う探索で証明した。6×6では14積を除外し、17積の行に左右同一を示す `(Sym.)` が付く。7×7の22積の行も `(Sym.)`。同表の8項の行は8×2と8×3である。§5 と §6 は全階数1生成元での探索が大きくなる場合の制約と計算量を説明している。[BDEZ §5–6](https://citeseerx.ist.psu.edu/document?doi=79c498ea14c6936af109834302753d92065cabcc&repid=rep1&type=pdf)
- Covanov（2019）の Theorem 27 は一般の双線形写像に対して対称性を使う網羅アルゴリズムの正しさを示す。§7 Table 3 の多項式の行は切断積や巡回積であり、結論は `ShortProduct6` 以上に必要な部分空間の軌道データの計算・保存を課題として挙げる。この論文には全積の6・7・8項に対する新しい最適値は報告されていない。[Covanov §7–8](https://arxiv.org/abs/1705.07728v3)
- NIST §4.2 は左右同一の7項21積を排除している。一般の7項に対して制限で利用できる下界は、今回の照合では19。従って8項25積の両入力を任意の対応する7項空間へ制限した場合、消える積の上限は上記の既報下界からは6、左右同一の構成の制限でも左右同一が保たれる場合は3になる。[NIST §4.2](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Wang Theorem 2](https://arxiv.org/abs/2603.07280v11)

## 線形項の比較

8ブロックの既報の式は NIST §4.3 の `M(8m) ≤ 26M(m)+147m−40`。同じ26積に対する今回の線形回路の係数と検証方法は [LINEAR.md](LINEAR.md) に記載した。Chen–Kauers §5 の表は積数を報告している。照合した一次文献では今回と同じ8ブロック線形項を確認できなかった。[NIST §4.3](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Chen–Kauers §5](https://arxiv.org/abs/2502.06264v1)


Find–Peralta の刊行版 Table 4 における6項の区間は15〜17。NISTに置かれた同論文の旧ドラフトには16積を除外する記述がある。ドラフトの引用した符号定理は距離が次元以上の場合を扱っており、そこで使う双対側のパラメータには仮定が当てはまらない。現在の区間 16〜17 の下端は Wang v11。Wang は一方の入力の部分空間をランクを保つ作用で軌道にまとめ、平坦化・可除退化・積の強制・部分空間への制限と置換を動的計画で合成する。公式の6項証明では全空間に16を得ており、一方の超平面の15軌道には14が1つ、15が14ある。公開した片側の不等式を全部同時に満たす16本の形式の多重集合が存在するため、この不等式だけでは17を導けない。この観測は各不等式の右辺を公開証明書に依存する。今回、6項の制限下界は同じ証明書を別実装で全件再検査した。[Find–Peralta 刊行版](https://pmc.ncbi.nlm.nih.gov/articles/PMC6774206/) · [旧ドラフト](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=920783) · [Wang v11 §3–6, Table 4](https://arxiv.org/abs/2603.07280v11) · [証明コードの固定コミット](https://github.com/wcgbg/tensor-rank-lower-bound/tree/9db3d215267932ba3e8801a10655a2d538ed13d8)

## 具体的なゲート数の出典

- Cenk–Hasan は不等長の分割や補間を含む基準。数値は Find–Peralta 刊行版 Table 2・5 が掲げる再帰および比較列から採った。[Cenk–Hasan 原論文の版](https://open.metu.edu.tr/handle/11511/30596) · [Find–Peralta Table 2・5](https://pmc.ncbi.nlm.nih.gov/articles/PMC6774206/)
- Bernstein の表は同じ全積の XOR+AND 数を載せ、2009年の論文 §2 にも主要サイズの表がある。[著者のゲート数表](https://binary.cr.yp.to/m.html) · [Batch Binary Edwards, §2](https://www.iacr.org/archive/crypto2009/56770315/56770315.pdf)
- 比較表には Çalık らの Table 2、De Piccoli–Visconti–Rizzo の Table 2、Li らの Figure 2 の256・512項も含む。96項の比較値は6993、128項は11280。256・512項では Li らの上界29005・68446が比較中の最小である。[Çalık ら](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [De Piccoli–Visconti–Rizzo](https://air.unimi.it/handle/2434/640967) · [Li ら](https://arxiv.org/abs/1802.03932v2)
- Chen–Kauers は2025年の多項式乗算のフリップグラフ探索で8項26積を報告する。今回照合した版 §5 には、その26積に対応する XOR ゲート列・8分割再帰の線形項が掲載されていない。今回の8分割と比較できる既報の式は上記 NIST のものが基準になる。[Chen–Kauers v1 §5](https://arxiv.org/abs/2502.06264v1)


## 今回検証した一般ランク

刊行済みの比較区間は上の16〜17。Çalık ら §4.1 は左右同一の形式を候補に16積を探し、一般の乗算数が17との予想を記している。Wang v11 の16下界は左右独立にも適用される。今回はその制限表を独立に再検査し、D’Ambrosio と Wang が行列積に使った片側形式の容量制限、および出力空間による新たな絞り込みを6項に適用した。結果は左右独立の**一般双線形ランク17**。照合した一次文献では、一般の6項に対する17の既証明は確認できなかった。17積構成自体は既報。より広いAND回路の乗算計算量は別の問題である。[Çalık ら §4.1](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Wang v11](https://arxiv.org/abs/2603.07280v11) · [Wang の容量と台の方法](https://arxiv.org/abs/2609.06725v2) · [今回の証明](RANK.md#exact-rank-17)

Wang v11 の7項一般ランク下界は19。Çalık らの22積上界は、保存した係数表で再検査できる。今回の20下界は、Wang の7項証明書の数値に依存せず、出力の係数行列と部分空間ごとの多重度から再生できる。[Wang v11](https://arxiv.org/abs/2603.07280v11) · [Çalık ら §4](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [7項の証明](RANK.md#seven-term-lower-bound-by-restriction-profiles)

20積も一般の場合に排除され、今回の7項の区間は21〜22となった。Wang v11 の比較値19と、左右同一のクラスを調べたNISTの結果は対象範囲が異なる。今回の証明では左右を同一と仮定せず、片側の17形式の対和だけで最後の排除が成立する。[Wang の公式結果表](https://github.com/wcgbg/tensor-rank-lower-bound/tree/9db3d215267932ba3e8801a10655a2d538ed13d8/summary/our_results) · [証明](RANK.md#excluding-twenty-products-by-pair-sums)

今回の7項下界21を使うと、8項25積を7項の全積と同型な空間に制限して消える積は高々4個。異なる有理点で両入力を制限したときに2本を消せるため、8項全体の一般ランクは23〜26になる。[制限の照合](RANK.md#excluding-twenty-products-by-pair-sums)

Wang の行列積に対する容量・配置法は、制限で消える第1因子の数から候補を絞る。今回の7項21積では、制限した係数行列に指定積を追加して、消失数からその右因子まで制限した。同時に全ての非零入力対で少なくとも1本が働いてもこの条件を通る多重集合があり、異なる多項式積を返す入力対どうしを区別する追加条件で排除した。公開する具体的な成果はこの条件表・正例とDRATである。[Wang v2、第1節・第4節](https://arxiv.org/abs/2609.06725v2) · [検証の範囲](PROFILE_CUTS.md)


7項の固定残差には Çalık ら §4.2 の22積表、および Fan–Hasan 型の多項式 CRT を使った。二つの三次体だけの乗算に12積必要という点は、Wang v11 の長さ7の二元巡回畳み込みのランク13から既に従う。今回は元の入力を二体へ射影できることと、単元49個を使う別の排除を有限検査した。9種類の出力座標に関する必要条件、三次ジェットを含む非対称な種、そこからの5積の再割り当ては、本リポジトリの係数表と列挙で検査する。[Çalık ら §4](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [Fan–Hasan](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf) · [Wang v11](https://arxiv.org/abs/2603.07280v11) · [検証範囲](RESIDUALS.md)


NISTの公開プロジェクトページにも8分割の既報値 `26M(m)+147m−40` が記載されている。今回の三次ジェットCRTは `26M(m)+133m−36`。96項・128項は照合した一次資料でそれぞれ6,993・11,280ゲートに対し、独立に合成・検査した回路は6,942・11,166ゲート。Chen–Kauers §5 は次数(7,7)の積数26を報告している。同論文から当該26本の全係数表を取得できなかったため、その特定の構成のXOR数は未比較。今回の比較表は出典を特定できた値と同一の再帰カタログを対象とする。[NISTプロジェクト](https://csrc.nist.gov/projects/circuit-complexity) · [Chen–Kauers v1](https://arxiv.org/abs/2502.06264v1) · [回路比較](LINEAR.md)

8項の空間外2本・3本の検査では、Fan–Hasan 型の二元多項式 CRT と、BDEZ の階数1行列による部分空間被覆の定式化を使った。出発点の26積上界は既報である。ここで検証した対象は、有理点の次数を指定した各座標系における空間外2本の最小コストと、空間外3本での25積排除である。[Fan–Hasan](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf) · [BDEZ](https://citeseerx.ist.psu.edu/document?doi=79c498ea14c6936af109834302753d92065cabcc&repid=rep1&type=pdf) · [範囲と証明書](OUTSIDE_PAIRS.md)
