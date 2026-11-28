# CRT で局所入力形式を固定した SAT 探索

CRT の各局所写像から得られる入力形式の空間を使う。8項では順に `x²`、`(x+1)²`、`x²+x+1`、`x³+x+1`、`x³+x²+1`、無限遠の3ジェットであり、番号は0始まり。6項では最後から2番目の三次法を使わず、無限遠の幅は2。7項では無限遠の幅は1。[Fan–Hasan Table I](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf)

各空間の非零形式を `u` とし、左右同一のプールでは `uuᵀ`、左右独立のプールでは同じ空間から得たすべての `uvᵀ` を候補に加える。指定した二つの局所空間を混ぜる試行では、その和空間にも同じ操作を行う。他の局所写像からはCRTシードの積を固定し、選んだ積の個数に含める。ここで調べるのは指定した候補集合と固定条件を持つ構成である。

## 符号化

候補の行列を列として並べ、各出力行列をその列の線形結合で表す。一つの解と列写像の核の基底を消去法で求めると、出力行列1個あたりのすべての表現はその解と核ベクトルの XOR で得られる。SAT変数で核ベクトルの選択を表し、積が選ばれていなければ対応する座標が0であることを課す。固定する積は選択を強制し、逐次カウンタで選択積の総数を制限する。SAT解は係数表に変換し、独立の係数チェッカーで検証できる。

`--project-fixed` は固定した積の個数を予算から引き、その張る空間を法として候補と出力を投影する。固定積で吸収できる差を持つ候補は一つにまとめられる。出力の像の基底だけを残せるため、元と同値の小さいCNFが得られる。

## 検証結果

左右同一の8項では、各候補を一つの局所空間から取る30積プールで、26積が可能で25積はUNSAT。さらに二つの空間を混ぜる15通りのうち、混ぜる空間に二次以下の法が含まれる12通りで25積を排除し、12通りすべてのDRAT証明を検証した。残る3通り `(3,4),(3,5),(4,5)` は通常の符号化と `--project-fixed` の両方で、10万衝突を上限として打ち切った。左右独立の試行は、混ぜない条件と `(0,1)` の混合条件のいずれも15万衝突で打ち切った。

6項は同じ局所混合の10通りで、17積の試行がUNSATで終了した。小さい正例として `(0,1)` の混合条件の18積を復元し、396係数を検証した。7項21積は15通り中14通りがUNSATで、`(3,4)` は10万衝突で打ち切った。6・7項のUNSAT件数はソルバー結果である。

## 証明の再検査

`python-sat==1.8.dev24` を利用する。通常の有界探索では CaDiCaL、DRAT の出力には Glucose を使った。証明の検査には drat-trim の `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` を使用した。[drat-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

```sh
python -B crt_sat.py 8 25 --encode-only --dimacs /tmp/crt8-local.cnf
drat-trim /tmp/crt8-local.cnf proofs/crt8-local-r25.drat -w
python -B crt_sat.py 8 25 --mix 0 1 --fixed 2 --fixed 3 --fixed 4 --fixed 5 \
  --encode-only --dimacs /tmp/crt8-mix01.cnf
drat-trim /tmp/crt8-mix01.cnf proofs/crt8-mix01-r25.drat -w
python -B crt_sat.py 8 26 --output /tmp/crt8-sat26.txt
python -B verify.py --self-test /tmp/crt8-sat26.txt
```

8項の混合12通りの証明を再生成するコマンドは以下の通り。Bashを使用する。

```bash
for i in 0 1 2; do
  for ((j=i+1;j<=5;j++)); do
    fixed=()
    for k in 0 1 2 3 4 5; do
      if ((k!=i && k!=j)); then fixed+=(--fixed "$k"); fi
    done
    name="/tmp/crt8-$i-$j"
    python -B crt_sat.py 8 25 --mix "$i" "$j" "${fixed[@]}" \
      --conflicts 300000 --dimacs "$name.cnf" --proof "$name.drat"
    drat-trim "$name.cnf" "$name.drat" -w
  done
done
```

## 三次の二箇所を混ぜたケース

固定積の張る空間で割ったあと、対象空間をさらに法とする。追加候補が張る空間の対象空間を法とした次元は、追加予算から対象の次元を引いた値以下。階数1候補の独立な剰余類をその上限まで全列挙し、各候補空間の元の積で対象が張れるか調べた。予算未満の候補空間は候補で拡張できるため、この上限での検査で足りる。独立チェッカーは全独立剰余類の集合を直接列挙し、探索側の正規化を用いない。

| 混合箇所 | 探索側の正規化後の候補空間 | 独立検査の基底集合 | 結果 |
| --- | ---: | ---: | --- |
| (3,4) | 5,818,132 | 6,997,132 | 25積以下を排除 |
| (3,5) | 451,097 | 487,028 | 25積以下を排除 |
| (4,5) | 451,097 | 487,028 | 25積以下を排除 |

```sh
g++ -std=c++20 -O3 verify_rank_span.cpp -o /tmp/poly8-verify-span
python3 -B rank_span_cases.py crt 8 25 | /tmp/poly8-verify-span
```

これで左右同一のCRT混合プール15通りすべてに排除結果がある。12通りはDRATを再生成して検査し、残り3通りは上記の有限列挙で検証した。6項では `(0,1)` の混合と `2,3,4` の固定について、17積のDRATと18積の396係数を検査した。一括実行は `./verify_all.sh`。これらの結果の範囲は指定したプールと固定条件。
