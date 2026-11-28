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
