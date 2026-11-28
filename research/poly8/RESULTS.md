# F₂ 上の多項式乗算

## 2026-11-28 23:03 JST — 起点

- ワークツリーは `/workspace/math-poly8-rank25`、ブランチは `research/poly8-rank25`。取得した `origin/main` は `2227d8886a376295d6ea09ee07c03bb14f51443a`。既存の専用ワークツリー・ブランチと `RESEARCH_PLAN.md` は見つからなかった。
- 仮説は、26積の一部を保持して商空間で必要な方向を調べれば、置換候補を大幅に減らせること。
- NIST公開版 *Searching for best Karatsuba recurrences* §4.1–4.3 から `nist6.txt`、`nist7.txt`、`nist8.txt` を転記した。各行は左入力・右入力・出力係数の順であり、左端が添字0。出力列は論文の R の列、左右入力は T の行。[NIST PDF](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663)
- `python verify.py --self-test nist6.txt nist7.txt nist8.txt` で全396、637、960等式に合格し、出力係数を1ビット反転した各構成を拒否した。
- 次に左右同一の探索を実行し、同じ範囲を左右独立に広げる。近傍に候補がなければ、種全体を含む上位空間を使って6・7項でも働く削減条件を試す。

## 2026-11-28 23:14 JST — 近傍の全数判定

### 固定削除探索

`research/poly8/` 内で実行する。C++20、Python 3.10 以降、Lean 4.19.0 で再実行できる。

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic search.cpp -o /tmp/math-poly8-search
python -B verify.py --self-test nist6.txt nist7.txt nist8.txt
for n in 6 7 8; do
  for mode in symmetric independent; do
    /tmp/math-poly8-search "nist$n.txt" "$mode" 1 4 0 "/tmp/poly$n-$mode-candidate.txt"
  done
done
lean ./Correctness.lean
```

各サイズ・各モードで `k=1,2,3,4` の全削除マスクを処理した。すべてのマスクについて次元不足、余裕0または余裕1のいずれかであり、候補は0件だった。下表の件数は片方のモードあたり。両モードで同じ件数だった。

| 項数 | 削除マスク | 次元不足 | 余裕0 | 余裕1 |
|---:|---:|---:|---:|---:|
| 6 | 3,213 | 3,163 | 50 | 0 |
| 7 | 9,108 | 9,013 | 95 | 0 |
| 8 | 17,901 | 17,305 | 594 | 2 |

`Correctness.lean` の `correct_of_coefficients` は係数恒等式から任意の入力での正しさを導く。8項の具体例では `nist8.txt` を読み込み、`native_decide` で積数26と全960係数を検査して `nist8_correct` を得た。Python チェッカーは Lean と探索コードから独立している。

### 削除本数によらない境界

仮説は、固定削除探索の上限を伸ばす前に、シード全体の外に出る方向が一つまでの構成を一括で判定できること。6・7・8項に適用し、C++ の双対部分空間列挙と Python の独立な制約探索が一致した。主張と網羅性の根拠は [METHOD.md](METHOD.md) に記載した。

```sh
for n in 6 7 8; do
  for mode in symmetric independent; do
    /tmp/math-poly8-search "nist$n.txt" "$mode" extensions "/tmp/poly$n-$mode-extension.txt"
  done
done
python -B verify_extensions.py --symmetric nist6.txt nist7.txt nist8.txt
python -B verify_extensions.py nist6.txt nist7.txt nist8.txt
```

| 項数 | V 内の階数1行列（左右独立） | W 内の階数1行列 | C++ が列挙した双対2次元空間 | C++ が階数検査した外側の類（左右独立） | Python の追加集合（左右独立） |
|---:|---:|---:|---:|---:|---:|
| 6 | 3,969 | 18 | 651 | 206 | 5,006 |
| 7 | 16,129 | 22 | 43,435 | 1,390 | 5,050 |
| 8 | 65,025 | 28 | 698,027 | 5,560 | 39,436 |

実行した探索はすべて完了し、タイムアウトはなかった。8項の25積は得られていない。各シードの `W` を法として像の次元が2以上になる構成は、固定削除探索で排除した範囲を除き未探索。次に試す異なる方針は、Fan–Hasan の CRT 構成を独立のシードとして復元し、元のシードと異なる積行列の張る空間から探索すること。[Fan–Hasan](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf)

### 先行研究との照合

- Fan–Hasan の CRT 法と NIST §4.3 は8項の26積上界を与える。NIST §3–4 は左右同一の双線形積を探索し、8項では単項式の積などを固定して空間を絞っている。今回の排除条件は、§4に掲載された各シードの `W` を基準とする条件で、左右独立の積まで含む。[Fan–Hasan](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf) · [NIST論文](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) · [NISTの公開問題](https://csrc.nist.gov/projects/circuit-complexity)
- Chen–Kauers §5 はフリップグラフを用い、入力の次数がともに7の場合に26積を報告している。[Flip Graphs for Polynomial Multiplication](https://arxiv.org/abs/2502.06264)
- Wang の表1は6・7・8項の全積に対し、積数の大域的下界16・19・21を報告している。本結果の下界2は指定したシードの外に必要な次元に関するものである。照合した資料ではこの3シードに対する同じ排除結果を確認できなかった。[Automated Lower Bounds for Bilinear Complexity over Finite Fields](https://borowiecki.dev/pdf/2603.07280)

## 2026-11-28 23:30 JST — 二次元拡張の試行

仮説は、外側の積の類ごとの最低個数と、類内差分から消せるシード座標を合わせると、候補を絞れること。6・7・8項の左右同一の小さい候補集合で先に測った。2類のケースと3類のケースで使用パターンを別に数える。

| シード | 2類の使用パターン → 通過 | 3類の使用パターン → 通過 | 通過後に検査した外側部分集合 |
|---|---:|---:|---:|
| NIST 6 | 105 → 25 | 35 → 35 | 12,405 |
| NIST 7 | 528 → 83 | 363 → 240 | 31,488 |
| NIST 8 | 528 → 0 | 1,347 → 39 | 831 |
| Fan–Hasan 8 | 190 → 0 | 1,721 → 32 | 240 |

```sh
for n in 6 7 8; do python -B crt_seed.py "$n" >"/tmp/math-poly8-crt$n.txt"; done
python -B verify.py --self-test /tmp/math-poly8-crt6.txt /tmp/math-poly8-crt7.txt /tmp/math-poly8-crt8.txt
python -B symmetries.py nist8.txt /tmp/math-poly8-crt8.txt
python -B extensions2.py --exact nist6.txt nist7.txt nist8.txt /tmp/math-poly8-crt8.txt
python -B verify_symmetric2.py nist6.txt nist7.txt nist8.txt /tmp/math-poly8-crt8.txt
```

NIST 8の通過率は `39/1875 ≈ 2.08%`。左右同一で余剰次元が2のケースは、フィルターを使わず別の階数判定で全候補を調べても改善がなかった。独立な再検査では NIST 8で15,642個の二次元部分空間と156,164個の追加集合を処理した。Fan–Hasan のCRTから復元した積数は6・7・8項で18・22・26。8項ではNISTの空間の対称変換による軌道6個とCRTの軌道3個は交わらなかった。次は反対称化で類の列挙を絞り、左右独立まで広げる。

## 2026-11-28 23:50 JST — 左右独立の排除と線形回路

左右独立の二次元拡張を全数検査した。シードの空間を法とする3つの非零類をすべて使う場合、列挙数を別のC++コードで全剰余類対から照合した。前回完了した0・1次元を合わせると、下表のシードに対する改善構成には少なくとも3次元の外側の像が必要である。今回の全数判定にはタイムアウトがなかった。

| シード | 非零類 | 2類の使用パターン → 通過 | 3類の使用パターン → 通過 | 検査した外側部分集合 |
|---|---:|---:|---:|---:|
| NIST 6 | 2,651 | 470,935 → 2,156 | 77,100 → 3,318 | 2,951,275 |
| NIST 7 | 13,110 | 3,007,378 → 9,331 | 653,426 → 6,872 | 6,991,874 |
| NIST 8 | 57,711 | 21,304,128 → 13,262 | 5,116,532 → 8,178 | 11,551,359 |
| Fan–Hasan 8 | 57,724 | 21,415,240 → 13,323 | 5,114,035 → 8,632 | 9,234,282 |

外側部分集合は類の座標のずらしと、3類なら原点和を保つ場合をまとめた件数。8項の二次元拡張とは別に、4項の10積構成から、候補を既知の9積と種に限った試行で実際に9積を出力した。新構成の外側の次元は2で、112係数すべてに合格した。6項CRTの18積からは、1次元拡張で既報の値に一致する17積を見つけ、396係数を独立検査した。

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic search.cpp -o /tmp/math-poly8-search
python -B extensions2.py --independent --exact nist6.txt nist7.txt nist8.txt /tmp/math-poly8-crt8.txt
/tmp/math-poly8-search nist8.txt independent triangles
/tmp/math-poly8-search /tmp/math-poly8-crt8.txt independent triangles
python -B verify_extensions.py /tmp/math-poly8-crt8.txt
/tmp/math-poly8-search /tmp/math-poly8-crt6.txt independent extensions /tmp/poly6-crt-reduced.txt
python -B verify.py /tmp/poly6-crt-reduced.txt
python -B -c 'from flip_walk import karatsuba; print(*karatsuba(4), sep="\n")' >/tmp/poly4-karatsuba.txt
python -B extensions2.py --independent --exact fixtures/rank2-positive4.txt \
  --catalog /tmp/poly4-karatsuba.txt --output /tmp/poly4-reduced.txt
python -B verify.py --self-test /tmp/poly4-reduced.txt
```

### 符号制約の小サイズ試験

文献下界は [LITERATURE.md](LITERATURE.md) に整理した。提案の「7項は22積必要」は、左右同一の7項で使える。左右独立で確認した下界は19なので、8項25積の一般形に消失数3を課していない。

距離と積の制限だけでは4項の8積の台が残った。台の交差条件を加えると2・3・4項でそれぞれ2・5・8積を全数排除できた。5項12積は、交差条件のもとで基底を正規化した657,800通りを全数排除した。長方形の制限まで追加しても6項16積と7項21積には制約を満たす台があり、台の不等式だけで積の存在は決まらなかった。5項を同じMILPで解いた30秒の試行は時間切れだった。8項25積の排除にはこの緩和を使用していない。

```sh
python -B restriction_bounds.py --seeds nist6.txt nist7.txt nist8.txt /tmp/poly6-crt-reduced.txt
python -B restriction_bounds.py --fit 4 8 --exhaustive
python -B restriction_bounds.py --fit 4 8 --exhaustive --intersects --rectangular
python -B restriction_bounds.py --fit 5 12 --normalized-intersecting
python -B restriction_bounds.py --fit 5 12 --intersects --rectangular --time-limit 30
python -B restriction_bounds.py --fit 6 16 --intersects --rectangular --time-limit 30
python -B restriction_bounds.py --fit 7 21 --intersects --rectangular --time-limit 30
```

### フリップ探索と線形項

NIST、Fan–Hasan CRT、再帰Karatsubaの3種から、各20万ステップの有界ウォークを実行した。各ウォークは種より最大2積多い状態まで許し、512ステップごとにその時点での最良状態へ戻す。最良積数は順に26・26・27。これはサンプル探索であり、25積の非存在を示さない。保存した代表は入力交換・反転・`x→x+1` の軌道でまとめ、係数チェッカーで検査した。

```sh
python -B -c 'from flip_walk import karatsuba; print(*karatsuba(8), sep="\n")' >/tmp/poly8-karatsuba.txt
python -B flip_walk.py nist8.txt /tmp/poly8-nist-walk.txt --steps 200000 --sample 40 --rng 0
python -B flip_walk.py /tmp/math-poly8-crt8.txt /tmp/poly8-crt-walk.txt --steps 200000 --sample 40 --rng 1
python -B flip_walk.py /tmp/poly8-karatsuba.txt /tmp/poly8-karatsuba-walk.txt --steps 200000 --sample 40 --rng 2
python -B verify.py /tmp/poly8-*-walk-sample*.txt
```

転置行列上のXOR探索を使い、NIST 8の線形項を `147m−40` から `137m−37` に下げた。6項も `82m−26`、7項も `103m−30` に改善した。各 `T,R,E` の係数を探索とは独立に検査し、`m=1,2,3,5,7` の全基底対でブロック配置を検証した。全 `m≥1` への転送は [LINEAR.md](LINEAR.md) に示した。次の異なる方針は、二次元の外に出ることが必要と分かった2つの8項シードについて、CRTの局所積を一部固定した条件付き探索で三次元以上の候補を作ること。

## 2026-11-28 23:58 JST — CRT の条件付きSAT

二つの局所入力空間だけを混ぜ、それ以外の種の積を固定する試行へ進んだ。8項・左右同一では25積を12種類の固定条件でUNSATとし、GlucoseのDRATを drat-trim で独立に検査した。三次の場所同士を混ぜる3条件は衝突数上限で打ち切った。固定積の空間を法として候補をまとめる同値な符号化でも、その3条件は上限までに決着しなかった。左右独立の少数の固定条件も上限到達。定義、上限、再実行方法は [CRT_SAT.md](CRT_SAT.md) に記載した。

8項の25積は得られていない。次に進める場合は、単に衝突数を増やす前に、三次の局所環2個の積を独立の合成問題へ射影する条件を試す。左右独立の一般の25積を対象とする場合は、今回排除した二次元までの近傍の外を扱う必要がある。

## 2026-11-29 00:25 JST — 証明の再検査と6項の符号条件

Lean を4.19.0に固定し、6・7・8項の係数表では `native_decide` をカーネルの決定手続きに置き換えた。8項の低次数を含む12混合をすべて再生成しDRATを照合した。6項の固定CRTプールでは17積のDRATと18積の396係数を照合した。

6項16積には左右の評価語に最小距離6が必要。距離7以上を仮定すると残余符号 `[9,5,≥4]` が必要になり、5,005通りのパリティ検査列を排除した。5項は残余符号の65,536通りの持ち上げを排除し、13積の225係数も検査した。次の方針は、16項の長い衝突制限を伸ばす前に入力の重み6とWangの制限表を使うこと。コマンドは [RANK.md](RANK.md)。

## 2026-11-29 00:50 JST — 任意長ブロックと三次CRT

6・7・8分割の転送を Lean で検査した。各回路のゲートを保存したまま、実際のビット配置と全入力での正しさを確認した。式は Find–Peralta 最終版 (8) と一致する。T₈ の予算23はDRATで排除し、24のモデルと保存済み回路を検査した。ゲート比較CSVを512項まで生成し、96・128項は既報の子回路から実際に組み上げ全係数を独立検査した。

三次の場所を混ぜるCRTの3通りは、固定積で割って対象空間で割った候補基底を全数検査した。`(3,4)` は6,997,132、`(3,5)` と `(4,5)` は各487,028基底で、指定したプール内の25積以下を排除した。再実行は [CRT_SAT.md](CRT_SAT.md) の独立スパン検査。

## 2026-11-29 01:06 JST — 有界SATと台の列挙

6項の重み6を15軌道に分け、各500,000衝突を目安に試行した。15通りの設定は上限で終了し、非存在の証拠には数えない。符号化の異なる予備試行では37の1通りだけDRATを検査できた。5×6の15積と、積行列の商に直接基底を入れる6項符号化も上限に達した。

Wang の制限表で、非アンカー形式60個の重複を禁止し、3つの評価アンカーのうちどれを二重に使うかで分割した。初期見積もりは20万節点あたり0.17〜0.29秒。生の組合せ全体の試行は避け、最小非アンカー形式ごとの147ジョブと二重アンカー3個の場合に分けた。最初の500万節点で打ち切った4ジョブだけを再開し、すべて網羅した。次はSATを拡大する代わりに、残る台の出力空間を直接検査する。

## 2026-11-29 01:17 JST — 6項の一般ランク17

Wang の547軌道・2,825制限空間・108,043置換葉を別実装で検査した。16積の全台3,149件を別のC++列挙で照合した。578軌道のうち、548は許容出力が空、29は必要な出力空間を張れない。残る1軌道の左右相対2通りは `(i,j,k)=(1,0,1)` が生成できず、DRATも2通りとも検査した。17積の396係数が通り、左右独立でランク17。独立チェックは27秒。プロファイル被覆の補助SATは二重アンカー1個・2個の先頭2のケースのみDRATを検査し、二重アンカー0個の先頭2は時間切れ。全体の被覆には、全探索を終えた独立列挙を使う。

```sh
g++ -std=c++20 -O3 -march=native verify_profiles.cpp -o /tmp/verify-poly6-profiles
python3 -B verify_rank6.py /tmp/verify-poly6-profiles --survivors /tmp/poly6-survivors.txt
python3 -B profile_pair_sat.py /tmp/poly6-survivors.txt /tmp/poly6-pair-proofs
```

次の方針は、7項で既存の制限表と6項17の組合せが容量をどこまで縮めるかを調べること。公開物ではこの一般ランクとXOR上界を別々に引用・検証できるように整理する。

## 2026-11-29 01:25 JST — 7項への制限と公開準備

6項17を使って7項の左右を異なる有理点で制限すると、先に基底交換で入れた評価積を2本落とせる。7項全体では19が従う。6×7は右だけを制限して18以上。Wang v11 の7項制限表に同じ操作を適用すると、29,212空間のうち594空間で1上がる。7項の全体値は改善しなかった。29,212不等式をまとめた19積の片側整数モデルは60秒で打ち切り、可否は判定していない。再実行コマンドと制限の証明は [RANK.md](RANK.md#transfer-to-seven-term-restrictions) に記載した。

XOR回路の検証を一つのコミットにまとめ、6項ランク証明、文献照合、CLAIMS、引用メタデータ、ライセンスを追加して draft PR #1 に反映した。公開単位はXOR回路と6項ランク証明の二つ。個別に再現手順と主張の範囲を示した。

## 2026-11-29 01:34 JST — 公開検証の追加照合

6項の最後の左右2通りは、Leanでも許容出力を直接計算し、必要な係数を生成できないことをカーネルで検査した。一般ランクの主張は台の網羅列挙を含むためCで、最後の係数矛盾はL。候補一覧を1行削る試験では独立チェッカーが拒否し、既報17積には出力空間条件が通る。Wangの元のC++検査器でも、105個の forced-product 記録を同じ下界の平坦化で与えた証明の等価版を検査し、16の下界が通った。元の証明書データは改変せず同梱している。

## 2026-11-29 02:26 JST — 7項19積の独立排除

最初に594個の強化を既存の片側容量と交差させると、重複し得る非評価形式は8個、各評価形式は1回以下になる。残りを直接列挙する代わりに、入力を3〜6次元部分空間に制限した乗算の係数行列から、基底交換で同時に選べる積を確定した。部分空間の下界を小さい次元から再計算すると、19積の点容量は非評価124形式ですべて0、評価3形式で各1になった。4,698件の証明レコードを別実装で再生した。一般ランクは20以上、22以下。再現は [RANK.md](RANK.md#seven-term-lower-bound-by-restriction-profiles)。

初期の補助探索では、周囲の行列空間より大きい予算への基底拡張ができず、2次元の制限に誤判定が生じた。正例との矛盾で特定し、周囲の次元以上を可と扱うように訂正した。上記の下界証明はこの補助探索を利用しない。20積の片側探索を30万節点まで試した部分は打ち切り。次は左右それぞれの制限を同時に課す。

## 2026-11-29 02:40 JST — 20積の両側制限と正例照合

20積では非評価形式は各1回以下。評価形式を2回使う左側があれば、その評価の核への制限は6×7を18積以下で計算する。そこで6×7の片側配置を小さい問題として抽出した。入力部分空間への制限で生き残る積数が積出力の次元に等しければ、各出力はその空間に入り、各右形式も制限した係数行列空間に入る。基底交換で固定した3評価積の出力評価値は3次元の単位ベクトルになる。実装の正例として既知の6項17積・7項22積の両方がこの条件を通った。予備の6×7の779配置はすべて出力または右形式の許容次元が不足した。最初の240区分のうち11区分は500万節点で打ち切り、先頭2形式で分割して再開。779件はこの時点の観測数である。

20積全体の補助試行では、左右それぞれ1超平面に制限した6×6部分テンソルを、右の法線1・5・11について検査した。到達した下界は高々18。7項全体の20積除外には届いていない。7項の確定下界20を2つの異なる評価点で8項から制限すると、8項には22以上が従う。8項の構成探索は行っていない。

## 2026-11-29 02:51 JST — 6×7の18積を独立排除

未終了の11区分を604個の先頭2形式の区分に分割し、すべて完走した。別実装の降順列挙で、重複評価点0・1・2・3個の全配置が2,108・265・0・0件と一致した。67軌道の商空間判定も再計算した。別のPython検査器が、タイトな制限ごとに127個の右形式を実際の係数行列に照合し、1,436件を右形式、937件を出力の次元で排除。6×7の一般ランクは19以上。7項の20積解では、左右の各20本はすべて異なることが従う。全検査118秒。[証明・再実行](RANK.md#six-by-seven-and-the-form-of-a-twenty-term-algorithm)

次は評価3形式を除く17形式の136個の対和に注目する。対和の衝突が与える4形式の和はゼロなので、許される3次元の双対部分空間に絞れる。20積予算の右側にも同じ条件が独立に必要になる。

## 2026-11-29 03:06 JST — 7項の一般20積を独立排除

制限表を1,172個の商空間判定と18個の片側配置判定で強めた。評価形式以外の17形式に必要な、和ゼロの3形式組は候補1個、4形式組は候補1,004個。136個の対和の重複から4形式組が少なくとも8個必要になる。連結した4組を起点にした187軌道の試行では154,586,818節点を網羅し、17形式の集合は0件。独立チェッカーは交わる2組だけを起点に降順で列挙し、4分割の合計27,372種子・816,744,522節点ですべて排除した。両方とも打ち切りなし。一般ランクは21〜22、8項への直接の帰結は23〜26。[根拠・再実行](RANK.md#excluding-twenty-products-by-pair-sums)

21積では29,212個の片側容量を満たす配置が得られた。最初の3配置はタイトな制限の出力または右形式の次元不足で排除した。20積で使った17集合の議論を、そのまま21積に適用することはできない。
