# XOR 回路とブロック長への転送

NIST §4 の6・7・8項構成について、積数を保ったまま前処理 `T` と出力復元 `R,E` のXOR回路を構成した。表の深さはここに掲載した回路の値である。各行のファイルは `circuits/nist<n>-{T,R,E}.xor` にある。[NIST §4](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663)

| 項数 | 双線形積 | T XOR / 深さ | R XOR / 深さ | E XOR / 深さ | 今回の線形項 | NIST §4 の線形項 |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 17 | 13 / 8 | 30 / 5 | 56 / 8 | `82m−26` | `83m−26` |
| 7 | 22 | 17 / 5 | 39 / 7 | 69 / 8 | `103m−30` | `106m−31` |
| 8 | 26 | 24 / 7 | 52 / 8 | 89 / 9 | `137m−37` | `147m−40` |

## 全ブロック長での構成

`y=xᵐ` とし、各入力を長さ `m` の `n` ブロックに分解する。入力の各ビット位置で `T` を左右に適用した後、`r` 個の長さ `m` の積 `Pₜ` を得る。復元したブロック多項式の第 `s` 係数は `∑ₜ R[s,t]Pₜ` である。

ビット位置 `j<m−1` では、各積の `j` 番目のビットを `loₜ`、`m+j` 番目を `hiₜ` とする。最終出力の位置 `sm+j` は `∑ₜ R[s,t]loₜ + ∑ₜ R[s−1,t]hiₜ`。範囲外の `R` の行は0とする。これが `E` の `s` 行である。位置 `j=m−1` に高位ビットは存在せず、`R` がそのまま適用できる。従って全 `m≥1` で総コストは `rM(m) + 2m·#T + (m−1)·#E + #R` となる。特に

```text
M(6m) ≤ 17 M(m) + 82m − 26
M(7m) ≤ 22 M(m) + 103m − 30
M(8m) ≤ 26 M(m) + 137m − 37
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
