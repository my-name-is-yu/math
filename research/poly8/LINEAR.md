# XOR 回路とブロック長への転送

NIST §4 の6・7・8項構成について、積数を保ったまま前処理 `T` と出力復元 `R,E` のXOR回路を構成した。表の深さはここに掲載した回路の値である。各行のファイルは `circuits/nist<n>-{T,R,E}.xor` にある。[NIST §4](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663)

| 項数 | 双線形積 | T XOR / 深さ | R XOR / 深さ | E XOR / 深さ | 今回の線形項 | NIST §4 の線形項 |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 17 | 13 / 8 | 30 / 5 | 56 / 8 | `82m−26` | `83m−26` |
| 7 | 22 | 17 / 5 | 39 / 7 | 69 / 8 | `103m−30` | `106m−31` |
| 8 | 26 | 24 / 7 | 52 / 8 | 89 / 9 | `137m−37` | `147m−40` |

### 出力回路の再合成と三次ジェット構成

転置した出力行列に対し、入力・目標・中間信号のうち既知2信号のXORになるものを順に生成した。中間信号2個を外し、新しい信号1個を足して全目標を再び作れると、1ゲート以上節約できる。同数の中間信号を入れ替える試行と、異なる親の選択も用いた。掲載した回路のゲート数と深さを検証器で直接計算した。

| 構成 | 積 | T XOR / 深さ | R XOR / 深さ | E XOR / 深さ | 線形項 |
| --- | ---: | ---: | ---: | ---: | --- |
| NIST 6項 | 17 | 13 / 8 | 29 / 6 | 54 / 6 | `80m−25` |
| NIST 7項 | 22 | 17 / 5 | 38 / 6 | 67 / 8 | `101m−29` |
| NIST 8項 | 26 | 24 / 7 | 51 / 8 | 85 / 10 | `133m−34` |
| 8項CRT、0・1・∞の重複度3・1・3 | 26 | 24 / 8 | 49 / 11 | 85 / 13 | `133m−36` |

従来の8項出力回路はEの深さ9、89 XORであり、深さが優先される場合の比較用にそのまま収録した。別のCRTでは、有理点の重複度を3・1・3とするほか、二次既約式と二つの三次既約式を使う。三次体に使える6本の対称積の選び方は7通り、三次ジェットに使える5本の選び方は2通り。有理点の重複度が3・3・1または3・2・2となる全6配置で882種類の入力積集合を生成した。全882集合に初期回路を作り、有望な一部をさらに再合成した。保存した上界は重複度3・1・3の辞書順14番（0始まり）で達する。XOR数の全探索は行っていない。[係数表](fixtures/p8-jets-r26.txt)

```sh
python3 -B jet_seed8.py --inventory
python3 -B jet_seed8.py > /tmp/eight-jet.txt
cmp /tmp/eight-jet.txt fixtures/p8-jets-r26.txt
python3 -B verify.py --self-test /tmp/eight-jet.txt
python3 -B verify_block.py /tmp/eight-jet.txt circuits/jet8-T.xor circuits/jet8-T.xor circuits/jet8-R.xor circuits/jet8-E.xor 1 2 3 5 7
python3 -B refine_linear.py nist6.txt E circuits/nist6-E.xor --transpose --states 1 >/tmp/refined-E.xor
python3 -B linear_circuit.py nist6.txt E --check /tmp/refined-E.xor
```

最後の2行は短い探索の実行例で、55 XORの回路を再生成する。掲載上界の再現には保存済みの回路を使用する。`ReducedRecurrences.lean` は3種類のNIST表で入出力を保存したことを証明し、`JetRecurrence.lean` は別のCRT回路を960個の係数条件と境界接続から検査する。いずれも任意の正のブロック長に適用できる。

## 全ブロック長での構成

`y=xᵐ` とし、各入力を長さ `m` の `n` ブロックに分解する。入力の各ビット位置で `T` を左右に適用した後、`r` 個の長さ `m` の積 `Pₜ` を得る。復元したブロック多項式の第 `s` 係数は `∑ₜ R[s,t]Pₜ` である。

ビット位置 `j<m−1` では、各積の `j` 番目のビットを `loₜ`、`m+j` 番目を `hiₜ` とする。最終出力の位置 `sm+j` は `∑ₜ R[s,t]loₜ + ∑ₜ R[s−1,t]hiₜ`。範囲外の `R` の行は0とする。これが `E` の `s` 行である。位置 `j=m−1` に高位ビットは存在せず、`R` がそのまま適用できる。従って全 `m≥1` で総コストは `rM(m) + 2m·#T + (m−1)·#E + #R` となる。特に

```text
M(6m) ≤ 17 M(m) + 80m − 25
M(7m) ≤ 22 M(m) + 101m − 29
M(8m) ≤ 26 M(m) + 133m − 36
```

## 回路の検証と再生成

各 `.xor` ファイルの先頭は入力、ゲート、出力の個数。続く各ゲートは利用できる2つの信号の番号、最後に出力信号の番号を並べる。信号は0始まりで、入力、ゲートの順に番号が付く。検証器は探索プログラムを呼ばず、各信号を入力変数の係数マスクとして展開し、実際の `T,R,E` と一致することを検査する。続いてブロック内の積の配置も、指定した長さの全基底対で検査する。

```sh
for n in 6 7 8; do
  python -B verify_block.py "nist$n.txt" "circuits/nist$n-T.xor" "circuits/nist$n-T.xor" \
    "circuits/nist$n-R.xor" "circuits/nist$n-E.xor" 1 2 3 5 7
done
```

`T` は非目標の中間信号だけを分岐し、得られる目標信号を飽和させる探索で求めた。どの最適回路でも同じ線形形式を二度計算する必要はなく、目標信号が計算可能になった時点で前倒ししてもXOR数は増えないので、この分岐はゲート数に対して完全である。8項の `T` には24 XORが必要であり、掲載した回路は24 XOR・深さ7である。

`R,E` は転置行列のXOR回路をまず求めた。既知信号で各目標を表現する最小項数を保持し、新しいXOR信号により項数が減る目標を優先する。乱数で候補の選択に幅を持たせる。回路を逆向きにたどって各信号の寄与を足し合わせると、元の行列を計算する回路が得られる。探索は最適性を主張しない。下記の回数と種で同じXOR上界を再生成できる。保存した回路では信号の集合を保ったまま一部のXORを前の層に移した。

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic linear_search.cpp -o /tmp/math-poly8-linear
for spec in '6 13 2500 42 30000 88' '7 17 2500 42 30000 88' '8 24 12000 82 20000 81'; do
  read -r n t_budget r_trials r_rng e_trials e_rng <<EOF_SPEC
$spec
EOF_SPEC
  python -B linear_circuit.py "nist$n.txt" left --exact-inputs "$t_budget" >"/tmp/poly$n-T.xor"
  for kind in R E; do
    if [ "$kind" = R ]; then trials=$r_trials; rng=$r_rng; else trials=$e_trials; rng=$e_rng; fi
    python -B linear_circuit.py "nist$n.txt" "$kind" --transpose >"/tmp/poly$n-$kind.targets"
    /tmp/math-poly8-linear "/tmp/poly$n-$kind.targets" "$trials" "$rng" "/tmp/poly$n-${kind}t.xor"
    python -B linear_circuit.py "nist$n.txt" "$kind" --transpose-circuit "/tmp/poly$n-${kind}t.xor" \
      >"/tmp/poly$n-$kind.xor"
  done
  python -B verify_block.py "nist$n.txt" "/tmp/poly$n-T.xor" "/tmp/poly$n-T.xor" \
    "/tmp/poly$n-R.xor" "/tmp/poly$n-E.xor" 1 2 3
done
```

## Lean とコストの照合

Find–Peralta の刊行版 §4.2 式 (8) は `M(km) ≤ rM(m)+2m·s(T)+(m−1)·s(E)+s(R)` を用いる。Çalık らの Fig. 2 でも、線形項は同じ式を整理した `(2s(T)+s(E))m+s(R)−s(E)` である。各線形回路内で共有した XOR は一度だけ数える。左右の入力に各 `m` 個の `T`、重なる出力に `m−1` 個の `E`、重ならない最後の位置に1個の `R` を使う。[Find–Peralta §4.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC6774206/) · [Çalık ら Fig. 2、§4–5](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663)

Find–Peralta と Çalık らはいずれも §1 で回路の基底に AND、XOR、定数1を含めている。Lean の `M` は2入力 AND と2入力 XOR を各1ゲート、配線と信号の再利用を無料とし、定数1の入力を持たない。ここで追加する入出力回路は定数を使わないため、論文のモデルで選んだ最小の子回路にもそのまま接続できる。その子回路のゲート数を上式に代入すれば、論文のモデルでも同じ上界を得る。二つのモデルで最小値そのものが等しいという仮定は要らない。[Lean の定理と回路の対応](STATEMENTS.md)

`BlockCircuit.lean` は、配線、AND、XOR、共有可能な線形ゲート列、回路の順次・並列合成を持つ。任意の子回路を複製した実回路を定義し、すべての入力ビットで普通の畳み込みと一致し、計上したコストが式と等しいことを証明する。任意のXOR/AND DAGは、既存信号を配線で次の段に渡し、新規ゲートを一つずつ並列に加えると、同じゲート数の段階的な回路になる。学校式の回路からこのモデルでの最小ゲート数 `M` の存在も示す。`Recurrences.lean` はリポジトリ内の全9個の `.xor` を読み、ゲート参照・係数・境界重ね合わせをカーネルで検査する。各分割の `transfer` は子回路からの構成、`bound` は全 `m>0` の最小ゲート数の上界。

## SAT による固定行列のゲート下界

`linear_exact_sat.py` は、出力ターゲットと高々予算分の中間信号に、親2本と生成順序を割り当てる。行列の非零な目標係数マスクは各1ノードで共有し、入力信号である目標は追加ゲートを使わない。任意の最小回路について、同じ線形形式を再計算するゲートと未使用ゲートは除ける。0を計算するゲートを使う後続 XOR は、残るオペランドに置き換えられる。これで最小回路を符号化できる。逆に、トーナメントの推移性で得た順序のもとで、すべての利用ノードの親が来る向きに XOR ゲートをたどるとモデルから回路を復元できる。

| 固定行列 | 排除したゲート予算 | 検査済み上界 |
| --- | ---: | ---: |
| 8項の `T` | ≤23 | 24 |
| 8項の `R` | ≤38 | 51 |
| 8項の `E` | ≤74 | 85 |

`R`・`E` の排除には、転置行列のゲート予算27と38のDRATを検査した。全入力が使われ全出力が非零の回路を、各ノードへの寄与を逆順に XOR する回路にすると、入力数 `p`、出力数 `q` の元回路のゲート数 `s` に対し転置回路のゲート数は高々 `s+q−p`。各元ゲートは親方向に2寄与、各元出力は1寄与を送り、元の有効信号 `p+s` 個では最初の寄与は配線で済む。よってこの表の下界はそれぞれ39と75。表は個々の固定行列に関する結果で、再帰の線形項全体の最適性は未決着。

## 具体サイズの比較

`gate_bounds.py` は同一の基本回路・既知再帰・ゼロパディングのカタログに、表の6・7・8分割の線形項を置き換えて最小上界を計算する。比較の母集団は添付CSVに明記した。512サイズのうち基準カタログより小さいのは305サイズ。出典に数値のある107サイズでは、基準カタログとその出典の両方を下回るのが61サイズ。`gates_to_512.csv` の各行に利用した最上段の再帰または出典を記載した。96と128は元の12・16項回路を実際に読み込み、合成回路の全係数を別途検査した。[出典の内訳](LITERATURE.md)

### 別の26積構成

Fan–Hasan のCRT構成から生成した26積についても、保存した `circuits/crt8-{T,R,E}.xor` を検査した。XOR 数は (28,52,95) で、同じ数え方の線形項は `151m−43`。これはその回路の上界である。[Fan–Hasan Table I](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf)
