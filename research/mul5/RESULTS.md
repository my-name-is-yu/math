# Mul₅ の unrestricted XOR–AND 回路

## 2026-11-28 23:04–23:16 JST | 起点と独立再現

- `my-name-is-yu/math` の `origin/main` をフェッチし、SHA `2227d8886a376295d6ea09ee07c03bb14f51443a` から `research/mul5-and12` の専用ワークツリーを作成した。既存の専用ワークツリー、同名のリモートブランチ、`RESEARCH_PLAN.md` は見つからなかった。
- Morse の公開コードは `68dede67a4fdc23325bb0a6ecafb084777d4cefe` に固定した。`N5/Upper.lean` の13組の支持集合と9本の出力行を転記し、通常のキャリーレス畳み込みと全1,024入力で照合した。9,216出力ビットが一致した。`lake build +UnrestrictedBooleanMul.N5.Upper` と `lake env leanchecker UnrestrictedBooleanMul.N5.Upper` は固定 Lean 4.35.0-rc3 で成功した。`five_formula`、`five_computes`、`mul_five_upper` の公理出力は `propext`、`Classical.choice`、`Quot.sound`。 [上流 Upper.lean](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/UnrestrictedBooleanMul/N5/Upper.lean)
- `tight_minimal_mul_five_gate_cases` をソースで確認した。非冗長な最小回路の存在、`r ∈ {11,12,13}`、最終余剰次元 `r−9`、`MC(Mul 5)=r` の連言を証明する。11 と 12 は未排除で、13 の回路は `mul_five_upper` が与える。同じソースで `exists_tight_minimal_mul_five` と `lastQuadraticPrefix_defect_lt_final`、依存元で `no_circuit_of_final_defect_le_one`、`no_all_quadratic_circuit_le_twelve`、`elevenGate_final_oneHigh_of_lastQuadratic_defect_one` を確認した。最後の定理は最終の二次余剰・高次ランクが `(1,1)` になることを証明する。接尾部で全目標を得る可能性は残る。 [TightCircuit](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/UnrestrictedBooleanMul/N5/TightCircuit.lean) · [TightSuffix](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/UnrestrictedBooleanMul/N5/TightSuffix.lean)
- 無改変の固定 SHA で `lake build +UnrestrictedBooleanMul.N5.TightCircuit +UnrestrictedBooleanMul.N5.TightSuffix` を実行した。`CircuitPruning.lean:64–65` の公開定義から private な `oldPrefix_le_erasedPrefix` をドット記法で参照する箇所で失敗を確認した。互換性調整後のビルド結果は後の記録に追記する。
- `PROOF_REPAIR.md` の2ゲートを、上流の ANF 実装を使わず全真理値表から Möbius 変換した。共通の高次部分は `a0 a2 b0 + a0 b0 b2`。戻る二次部分は `a0 a2 + a2 b0 + a0 b2`。512個の目標空間平行移動で交代行列のランクは `{4: 8, 6: 32, 8: 248, 10: 224}`。単独の非零分解可能二次形式の交代ランクは2なので、戻った剰余類に分解可能な代表は存在しない。実際の履歴では `r0,r1,r∞` を3 ANDで生成し、続く2 ANDで `g,h` を作る。`g+h` は個々の AND の出力でなく、同じ高次方向を持つ2出力の和である。`N5.retainedQuadraticProduct_decomposable` が使う「因子が二次容量状態に属し、積そのものが二次で、その状態の外にある」という条件を、履歴を捨てて `g+h` に適用することはできない。 [修復記録](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/n5/PROOF_REPAIR.md) · [CapacityRestart](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/UnrestrictedBooleanMul/N5/CapacityRestart.lean)
- 上流の局所ビット探索、`not_firstOrderSaturation`、有理点の履歴チャート、そのチャートから一般回路への輸送に残る仮定を確認した。220通りすべてで `unknown` だった12ゲートの全域SATは再実行しなかった。選んだ方針は、最終二次余剰1・高次方向1の分岐に対する Mul₄ へのアフィン制限。9個の独立な有理点制限と、非零行列式を持つ192個の一次多項式行列を調べた。

```sh
python3 -B research/mul5/verify_morse.py
python3 -B research/mul5/verify_restrictions.py
```

## 2026-11-28 23:16–23:24 JST | 入力制限と到達可能な固定分岐

- `Circuit.gate_bound_of_affine_restriction` を Lean 4.35.0-rc3 で検証した。実際のゲートを代入してから冗長ゲートを削除し、制限先の下界に消えた独立ワイヤ方向の数を足す。`#print axioms` は `propext`、`Classical.choice`、`Quot.sound` を報告した。[証明と適用範囲](AFFINE_RESTRICTION.md) · [Lean](AffineRestriction.lean)
- 上流作業コピーに `oldPrefix_le_erasedPrefix` の可視性だけを変えるパッチを適用し、`CircuitPruning` をビルドした。`TightCircuit` と `TightSuffix` の再試行は別の依存元 `N5/E2/LowSetGeometry.lean` の公開定義から private な `pq0`、`threeU` などを参照する箇所で失敗した。`TightCircuit.lean` と `TightSuffix.lean` の宣言は固定 SHA のソース確認として扱う。`941da51` から指定 SHA までの両ファイルの差分は `module`、`public import`、`@[expose] public section` の追加だった。
- 10変数の非零分解可能形式174,251個を列挙し、非零で分解可能な代表を持つ剰余171,900個、有効クラス43個を確認した。9有理点制限で消えるクラスは5,409個。192行列に広げると有効42個を排除し、二次形式の座標と256ビット真理値表の両方で判定を照合した。公開されている有効クラス分類の定義に従った集計である。
- 実際の `u*V, (U+u+v)*(u*V)` の2ゲートは二次余剰1・高次方向1。行列 `[[1,t],[t+1,1]]` の制限で両余剰が消えるため、同履歴の完了には13 AND以上を要する。修復記録の `g+h` は有理点0の制限で消えるので、その既知履歴の11 AND完了も排除した。
- `P*` の固定の2ゲート履歴 `d=u*U, h=a1*d` は、192行列の4平行移動ずつ計768回で両余剰を保つ。他方、同じ高次ワイヤを保持し、二次容量を与えた状態では、上流の探索と独立のランク比較で目標を増やす最初の積がない。したがってこの固定履歴も11 ANDで完了しない。
- 残る仮定は、他の `P*` 高次代表、9有理点制限で消えなかった非有効クラス、高次相殺で後から生まれる二次余剰、高次方向2の分岐。12 ANDの全排除も残る。次は固定された `P*` の高次代表を、実際の二次容量内の因子対とアフィン部分で分類し、積の像のランク差を外積・消去で制御する方針が異なる。全域SATは使わなかった。
- Mul₃ の `UnrestrictedBooleanMul.mc_mul_three` は同じ固定版で実ビルドし、公理出力も上と同じ3件を確認した。制限先の Mul₄ の下界は Morse の公開定理と `N4.mc_mul_four` の固定ソースに依拠した。手元の `lake build +UnrestrictedBooleanMul.N4.Main` は依存モジュールのコンパイルまで進み、今回の停止条件に達した時点で打ち切った。 [Mul₄ 論文](https://arxiv.org/abs/2608.30238v1) · [固定ソース](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/UnrestrictedBooleanMul/N4/Main.lean)

### 再現コマンド

成果ブランチのワークツリーで、Python 3.12 の標準ライブラリだけで実行できる。

```sh
python3 -B research/mul5/verify_morse.py
python3 -B research/mul5/verify_restrictions.py
python3 -B research/mul5/verify_pstar_suffix.py
```

固定上流を別ディレクトリに取得して、上流の `lean-toolchain` を使う。下のコマンドは Bash 用。

```sh
mul5_artifacts="$(git rev-parse --show-toplevel)/research/mul5"
mul5_checkout="$(mktemp -d)/unrestricted-boolean-mul"
git clone https://github.com/GregoryMorse/unrestricted-boolean-mul.git "$mul5_checkout"
cd "$mul5_checkout"
git checkout --detach 68dede67a4fdc23325bb0a6ecafb084777d4cefe
mapfile -t mul5_mathlib < <(rg -I '^((public|meta) )*import Mathlib' UnrestrictedBooleanMul | awk '{print $NF}' | sort -u)
lake exe cache get "${mul5_mathlib[@]}"
lake build +UnrestrictedBooleanMul.N5.Upper +UnrestrictedBooleanMul.N3
lake env leanchecker UnrestrictedBooleanMul.N5.Upper
# 上流スナップショットのビルド失敗の再現は別に実行する。
# lake build +UnrestrictedBooleanMul.N5.TightCircuit +UnrestrictedBooleanMul.N5.TightSuffix
git apply --unidiff-zero "$mul5_artifacts/lean-4.35-compat.patch"
lake build +UnrestrictedBooleanMul.CircuitPruning +UnrestrictedBooleanMul.N4.Target
lake env lean "$mul5_artifacts/AffineRestriction.lean"
```

固定した `P*` 履歴について、上流の探索も別に実行できる。以下は上の上流チェックアウトをカレントディレクトリとして実行する。

```sh
PYTHONPATH=n5/verification/exploration python3 -B - <<'PY'
from target_tight_suffix_probe import ALL_ONES, A, B, TARGETS, X, basis_key, run_frontier, xor_all

u, v = A[0] ^ A[2] ^ A[3], A[1] ^ A[2] ^ A[4]
U, V = B[0] ^ B[2] ^ B[3], B[1] ^ B[2] ^ B[4]
d = u & U
state = basis_key([ALL_ONES, *X, d, A[1] & d, v & V, (u ^ v) & (U ^ V),
                   TARGETS[0], xor_all(TARGETS), TARGETS[-1]])
run_frontier(state, 'P* with retained a1*d', max_levels=1)
PY
```

## 2026-11-28 23:27–23:40 JST | P* の誕生順序と余裕補題

- 二次先行で「第1 AND が `P*`、第2 AND が高次」の場合は、実際に到達するワイヤ空間を1,557,540個と数えた。3〜6変数では生の因子対との照合も一致した。768個の Mul₄ 制限後に両余剰が独立に残るのは1,475,928個。前回と異なる `(a1+b1)*(u*U+b2)` を第2 AND とする固定履歴は、二次容量を加えても目標ランク5で停止した。
- 高次先行で有理点の3積の次に `u*r0` と `u*(r0+U)` を掛けると、非零三次部が相殺されて `u*U` が戻る。63個の実履歴を、積と余剰の順序を保存する多項式の変数変換・入力交換で10軌道にまとめた。真理値表で作用を照合し、交換前後の2履歴は直接探索でも一致した。10代表すべての目標ランクは5。
- 高次先行の直後に、両因子が有理点の二次状態から来る場合を分類した。四次では7色平面・61増分から `P*` に戻れない。三次では同じ有理色で、少なくとも片方の積が純剰余線形因子を持つ場合だけが残り、この2積で二次容量の外に目標方向は増えない。任意のアフィン補正を許した延長を83軌道で検査中。高次ワイヤを第2積の因子に使う場合や、有理点状態の外に出た後に二次余剰が生まれる場合は別に残る。
- 一般の余裕不等式 `rho + m <= k` を `Slack.lean` でビルドした。Morse の既存の N5 余剰分解と同じ勘定を一般の線形商で書いた。独立の候補回路チェッカーで、最適な Mul₂、Mul₃、Mul₄ の `rho` は0、二次余剰は順に0、1、2。Mul₅ の13 AND構成も再確認した。
- 4入力以下では全二次目標部分空間を検査した。4入力の2,825空間のうち、アフィン積の個数が目標次元を1だけ上回るのは、次元1で28、次元2で266、次元3で175空間。全空間のアフィン積上界は `m+1`。`m` ANDでの高次ランクは0で、4入力の二次出力ゲートの置換則も全ペアで検証したため、この範囲に一般回路と二次回路のギャップはない。5〜6入力について同じ網羅結論は出していない。

```sh
python3 -B research/mul5/verify_pstar_histories.py --all-orbits --jobs 3
python3 -B research/mul5/verify_pstar_return.py
python3 -B research/mul5/verify_pstar_first_two_restrictions.py
python3 -B research/mul5/check_mul_circuit.py
python3 -B research/mul5/verify_small_quadratic.py
# 固定 Morse チェックアウトで実行
lake env lean "$mul5_artifacts/Slack.lean"
```

## 2026-11-28 23:40–2026-11-29 00:03 JST | P* の両順序の排除

- 高次先行で `P*` が最初の非有理目標より先に生まれる場合を、低–低積と高次ワイヤの再利用に分けて検査した。再利用では吸収式 `zy=z` が18因子に絞り、288チャート・130,320補正から純剰余因子を持つ代表に移せることを確認した。2,196補正類すべてを83軌道で検査し、目標ランク5だった。
- 高次先行で `P*` より先に非有理目標を得ると、最初の目標は有理点一次ジェットに限られる。四次・三次の同高次条件と高次再利用の吸収候補12個で検証した。実際のゲートを真理値表で再構成した72状態を検査し、`P*` 容量を与えても目標ランク6だった。
- 二次先行では `P*` 容量と第1高次ワイヤの上の最初の目標取得を調べた。高次ワイヤを因子に使う12候補はすべて排除した。両方がランク1色の74,592組からは、既に検査した72個の一次ジェット後状態だけが現れる。ランク2色を含む場合は2,105,919個の差分を線形代数で検査し、目標取得がなかった。これで `P*` の二次余剰1・高次方向1の分岐は両方の順序で閉じた。有効43クラスすべてが排除された。 [証明と有限検査の範囲](PSTAR_HISTORIES.md)
- 6入力以下・4 AND以下では、一般回路で計算可能な二次写像を同じ AND 数以下のアフィン積へ転送できることを確認した。6入力では10,324,595終端増分、221,531個の異なる二次目標空間を検査した。6入力の GF(8) 乗算の目標が4アフィン積では表せないことを、列挙器の陰性対照として手元で検査した。 [余裕補題と小入力](SLACK_AND_SMALL_CASES.md)
- 残る11 ANDの主なケースは、非有効または分解可能代表を持たない二次余剰と、高次方向2・二次余剰0である。次は高次方向2の実履歴を取り、Mul₄ 制限での独立性を満たしても閉じるかを調べる。

```sh
python3 -B research/mul5/verify_pstar_high_feedback.py
python3 -B research/mul5/verify_pstar_cubic_family.py --jobs 3
python3 -B research/mul5/verify_pstar_first_jet.py --jobs 3
python3 -B research/mul5/verify_pstar_quadratic_first.py
g++ -std=c++20 -O3 -Wall -Wextra -pedantic research/mul5/verify_small_four_and.cpp -o /tmp/mul5-small-four-and
for n in 4 5 6; do /tmp/mul5-small-four-and "$n"; done
```

## 2026-11-29 00:03–00:45 JST | 土台の再構成と残る 11 AND 枝

- 11 AND の最終余剰 ((e,\rho)=(0,2)) には、二方向を全768の Mul₄ 型アフィン制限で保ち、一次ジェット空間の外に出る実ゲート履歴がある。((1,1)) で分解可能な代表が一つだけの場合にも別の履歴がある。どちらの指定された最終候補空間でも積の閉包は目標次元4で停止した。`python3 -B verify_certificates.py` で真理値表と閉包を独立再現した。これは二つの枝全体の排除にはならない。
- 無条件の「ある超平面で高次ランクが下がる」は、三つの有理積から作る四次ゲート ((r_0+r_1)(r_0+r_\infty)) で失敗する。`python3 -B verify_hyperplane_drop.py` は全2,046超平面で四次部が残ることを検査した。分解可能な代表を持つ171,900類のうち、192行列の全制限を生き残る149,152類には (P_*) と単独代表149,151類がある。分解可能代表を持たない類と高次方向2も残る。
- 固定 Morse 版の `lake build +UnrestrictedBooleanMul.N4.Main` が成功した。`N4.mc_mul_four` と `N4.mul_four_lower` を実際に監査し、`LocalMul5.mul_five_ge_eleven` と `LocalMul5.tight_minimum_range` の前提を解消した。いずれも公理は `propext`、`Classical.choice`、`Quot.sound`。TightCircuit/TightSuffix の未ビルド部分は [依存関係](DEPENDENCIES.md) に残した。
- 独立査読は `audit/audit_effective.py` 約2秒、`audit/audit_feedback.py` 約19秒。42/43、18吸収因子、四次から五次の378件、288チャートと130,320実現可能補正、2,196補正の8,784辺を照合し、83軌道を再現した。補正に使える容量の時期と、元の検査が直接照合していなかった項目を修正した。二次資料の2引用は削除。
- B2の狭い網羅検査を独立に実行した。`c++ -O3 -std=c++20 verify_small_four_and.cpp -o /tmp/mul5-small`、`/tmp/mul5-small 6 --five-early`、約10分30秒。高次が第2 ANDに生まれる2正規形で、合計37,730,438個の異なる4次元終端目標を全て5以下のアフィン積で実現できた。他の5 AND枝の網羅は残る。6・7入力のサンプルは探索に限って使い、主張一覧には入れていない。
- `verify_field_multiplication.py` は GF(8) の全64入力と全63線形超平面での各155初期積を個別検査した。相補的な線形超平面はアフィン平行移動で同じ二次射影を持つ。固定閉包の係数表を探索と独立のランク比較で検査し、6 ANDの厳密値を約27秒で再現した。

## 2026-11-29 00:45–00:56 JST | 転送の反例と公開単位

- 四ファイバーの重みから、軽い高次代表を持つ場合に一積で二次方向を残せることを一般の入力数で示した。同時に、別セッションが均等な出生を持ち、第4 ANDの後に局所置換が二回失敗する実回路を発見した。第4・第5・第6 ANDの高次部は同じ。新しい写像の一般最適値は6、全二次の最適値は7と独立に確認した。
- `./transfer-gap/verify.sh` は Lean 4.35.0-rc3 で `QuadraticTransferGap.six_computes`、`seven_computes`、`high_projections` をカーネル検査する。各公理出力は `[propext]`。Python の独立検査は全64入力と全1,024最終候補空間を約17秒、別の交代ランク検査は約0.2秒。クリーンな GitHub Actions では独立閉包検査が約12秒で完了し、push と pull request の両実行が成功した。
- Boyar–Find §2 の全ゲート二次以下の定義、§4 の一般の問い、Mirwald–Schnorr の1・2形式の範囲と照合した。題材を限定した draft PR を作成した。 [反例 PR](https://github.com/my-name-is-yu/math/pull/4) · [Boyar–Find](https://doi.org/10.1016/j.tcs.2018.02.023)
- 反例の数値下界は探索から独立した閉包検査により C。上界と高次ランクは L。独立した幾何の証明も記録した。次に異なる方針で確認するなら、交差ブロックの下界を Lean 化して下界側も L に上げる。Mul₅ の11 AND全排除と、2×2行列積の6 ANDおよび GF(16)・GF(32) の一般値は未決の作業として扱う。

## 2026-11-29 00:56–01:21 JST | 回路モデルの形式検証

- 反例の下界側を Lean に上げた。`GapLowerCertificate.lean` の `no_six_affine_products` は15ビット係数モデルで、4,096個の線形因子対をカーネルの `decide` で検証する。`GapCircuitLower.lean` の `no_six_quadratic_circuit` はこれを実際の ANF 回路モデルへ接続する。`no_five_unrestricted_circuit` は目標の独立性と次元勘定で一般5 AND以下も排除する。
- `GapCircuitExact.lean` で同じ5本の二次出力を計算する6 ANDと7 ANDの意味論的な回路を構築した。`RankOneGapCertificate.mc_gapTarget` と `RankOneGapCertificate.gapTarget_quadratic_exact` の公理は両方とも `[propext, Classical.choice, Quot.sound]`。係数モデルからの橋は約7秒、厳密値のファイルは約11秒でビルドした。独立版の高次ランク・上下界の全入力検査は別に維持した。 [厳密値の証明](GapCircuitExact.lean)
- `LocalTransfer.transfer_with_light_high` は、最初の高次ゲートまでに相対重み1/4未満の高次代表があれば、ANDを増やさず二次ワイヤ全体を保存する。`LocalTransfer.flatten_quadratic_circuit` は全二次回路を1段アフィン積に平坦化する。両方とも通常の3公理のみ。反例の高次出生は第4 ANDであり、任意の先行ワイヤを足しても4分の1未満にはならない。 [適用範囲](TRANSFER.md)
- 2×2行列積は `verify_matrix_slices.py` で全256入力を実行した。全255線形超平面で5アフィン積を排除できた。最初の高次が第2・第3 ANDに限られることを使う一般回路への帰着は文章で記録し、主張一覧では P とした。最初の高次の早期出生の同値変形を形式化すれば、この帰着をさらに検査できる。 [構造候補](STRUCTURED_CANDIDATES.md)
- 反例専用の draft PR は公開リポジトリでクリーン CI を通過した。DOI用の候補単位は独立検査が動く反例フォルダで、版と著者表記の確定後にアーカイブできる。 [反例 PR](https://github.com/my-name-is-yu/math/pull/4)

## 2026-11-29 01:21–01:29 JST | 公開前の再実行

- コミット `e6824e6` の再現用コピーで、固定キャッシュを用いて `MUL5_JOBS=3 ./research/mul5/verify.sh --full` を完走した。6入力・5 ANDの限定列挙は353秒、P*の83軌道は303秒、一次ジェットの72状態は220秒、二次先行の照合は174秒。二高次の144履歴と単独代表を持つ48履歴の追加検査も完了した。Mul₄ の確定下界と、それから導出する Mul₅ の11下界を含む27宣言の公理を監査した。
- コミット `832da45` の再現用コピーで、新しい反例の意味論的な回路証明を含む既定プロファイルを完走した。4,096因子対の係数証明書のビルドは91秒で、34宣言の公理を監査した。以降の差分は記録・表示と、クリーンな環境でローカル証明の Mathlib 依存をキャッシュ取得の対象に含める変更である。
- 二つの `CITATION.cff` が公式 CFF 1.2.0 スキーマに適合することを確認した。反例専用のリリース候補は `ef39d9a0c9869085e84c7a7bdbabaa87790b47cc`。著者表記と最終版の確定後に DOI 用アーカイブを登録できる。 [反例のリリース候補](https://github.com/my-name-is-yu/math/pull/4)

## 2026-11-29 01:33–01:45 JST | 5出力反例の出力射影

- 元の5出力の係数表と Lean 証明を保存し、その目標空間に含まれる3次元155個と4次元31個を全て検査した。1次元31個と2次元155個にも同じ検査を適用した。非零な真部分空間372個のすべてで一般と全二次の最小 AND 数が一致した。3出力は3・4・5が1・18・136件、4出力は5・6が3・28件。1・2出力の内訳も証明書に含む。
- 元の6ゲート回路と全372個のアフィン積回路を全64入力で照合。一般回路の下界は、最初に目標とアフィンの和空間から外に出る積と、その後に許される積の閉包で検証した。2・3・4次元で候補となる拡大空間はそれぞれ69,552・189,830・138,544件（射影ごとに集計）。最初の逸脱の次数は自由。探索側と検査側は別実装で、出力係数の1ビット破損と閉包証明書欠落を検査側が検出した。
- C。リポジトリ起点で `python3 -B research/mul5/projections/verify.py`、約52秒。上流定理、未証明の転送、SATへの依存はない。最初の3出力と二つの返りのうちの1方向を保つ4出力の3通りだけが5 AND、それ以外の4出力は6 AND。残る研究対象はこの5次元空間の外にある3・4出力写像。 [証明書と範囲](projections/README.md)

## 2026-11-29 02:17 JST | 元の5次元空間の外にある4出力反例

- ランク1の高次を共有する6ゲート回路で、二次目標の独立出力数を4本にできた。元の5出力の射影空間から外れることを係数で照合。先頭3積が張る空間のうち2方向を出力し、残る1方向を後続の二つの相殺結果へ個別に足す。4通りの補正のうち1通りで一般6対全二次7、他の3通りは一般6対全二次6。
- 独立検査 `python3 -B research/mul5/four-output-gap/verify.py` が全64入力と、二次6積の候補になる商の全698,027平面を照合（約1秒）。6本以上の分解可能形式を含む97平面でも生成ランクは最大5。各目標内の非零形式はすべて分解不能。一般5ゲートで高次を使えば、目標4次元・最初の非アフィン積・高次方向が独立な6方向を要する。
- `FourOutputGap.both_compute`、`FourOutputGap.same_nonzero_high` を固定 Lean で実ビルドし、公理出力はともに `[propext]`。次の検査はこの新例の3出力射影について、最初の積を条件に一般5ゲートの全履歴を閉包で評価する。

## 2026-11-29 02:25 JST | 新しい反例の3出力射影と適用範囲

- 3出力の15射影でも、一般回路と全二次回路の両方で厳密値を決定した。出力順を $(P,Q,R,T+u)$ とすると直交法線4・8・12の3通りが5 AND、残り12通りが6 AND。この12通りは入力の可逆線形変換と出力基底変換・無料のアフィン補正で同値である。各変換を二次形式に適用して検査した。
- 代表の一般5ゲート下界では、最初の非アフィン積651個を目標を法とした621類に分け、4つの実入力変換の全軌道辺を検証。34代表の閉包証明書は高次を含む履歴を許す。書き換え用の回路探索と独立な Python 検査器が通った（約9秒）。別実装の C++ でも、対称性を使わず12射影をそれぞれ621類すべてで検証した。
- `./research/mul5/four-output-gap/verify.sh` は4出力の全補正、3出力の全射影、固定 Lean の2宣言と公理出力を再現する。3出力で差のある他の写像は未決。今回の回路では、前の5出力空間に残る3方向を固定して第4方向だけを変えると差が生じた。 [新例の公開単位](four-output-gap/README.md)

## 2026-11-29 02:30–02:43 JST | 3出力・6入力全体への転送

- 新4出力回路の6個の積の全64線形結合から、アフィン項を法とした二次空間が $\langle P,Q,R,T,u\rangle$ の5次元と確定。3次元空間155個中、旧5出力の中に15個、新4出力の中に15個、共通は1個。残る126個の最適値は3が1個、4が18個、5が107個。すべてにアフィン積の構成がある。
- 6変数の二次係数15個に対して、1次元、2次元、3次元の順に目標空間を拡大した。各段の全非零商ベクトルを検査し、1,328個の旗の代表を明示的な可逆代入で144目標に移した。最適値を付けた全空間の個数は3・4・5・6の順に33,839,290、13,930,990,521、189,869,670,480、5,551,549,440。全209,386,049,731空間に一致。
- アフィン積のみの144構成を全64入力で検証。一般回路の下界には全真理値表のワイヤ空間と、最初にそこから出る積の剰余類を用いた。コスト6の8目標では余剰2を許し、一つの目標は内部に分解可能な積を含むため、最初の退出が高次になる場合も検査した。独立 C++ 検査器が全144の下界証明書を受理。新規の6入力結論はC。7入力以上の本質変数がある場合はこの分類の外であり、別の二高次方向の回路族を試す。

## 2026-11-29 02:43–02:50 JST | 二高次方向の族と独立照合

- 6入力上界の被覆と別に、積生成の探索を用いない C++ チェッカーが閉包証明書を再生した。全144代表で、係数表より1少ない一般 AND 数を排除。3積の33,839,290件は651個の分解可能形式から独立3本を直接数えて多重度を除く別計算でも一致。
- 高次部が $h,j,h,h+j$ となる実回路で、$H+K$ と $H+J+L$ による相殺を試した。任意のアフィン入力・任意の6係数に対して、両方の返りと2コアを6積で同時に得る恒等式を Lean で証明。公理出力は `'TripleTransfer.two_direction_rewrite' does not depend on any axioms`。
- 独立な7変数での特殊化について一般の上界を全128入力、下界を6入力への制限で検査。3出力15射影のうち2件が4、13件が5で両モデルが一致した。法線3の射影は共通極根基が0で本質入力7。残る境界は、この書き換えで閉じない、本質入力7以上の三つ組。[証明書単独の公開単位](triple-transfer/README.md)

## 2026-11-29 03:00–03:28 JST | 7入力で両方の切片が最適6でも同時には7を要する族

- 6入力の代表 (16897, 692, 1356) から出発し、三つの線形傾きで7入力化した。全262,144通りを64個の入力シアでまとめると、4,088類には6アフィン積、8類には7アフィン積の構成がある。後者には高次部分が相殺される実際の一般7ゲート回路も構成。すべての代表を全128入力で独立照合した。
- 例外の二次6ゲート下界は、探索時の6入力分解を使わず、7入力の2,667個のアフィン積の二次部分に直接戻って照合した。係数符号の7形、各ランク6成分の1,120個の三積分解を使い、片側で非最適な回路も含めて排除。上下の切片はどちらも最適6。例外8類・512写像は本質入力7。
- 入力7・独立な3出力の全非零成分が極化ランク6という条件で、6ゲート以下の一般回路を平坦化できる。高次ランク1の第4 AND出生では、先頭三つのアフィン積の6因子が独立になる。軽い代表が得られない二つの出生候補について、全21,600組の衝突の差が1アフィン積で生じることを検証。高次ランク2では第4ゲートでランク6の方向が戻る1,938記録がすべて第5ゲートで止まる。新しい査読セッションが全7座標・全2,047第1因子の別実装でこの零件を再現し、既知の正例を混ぜると検出できた。上流依存なし。正規形への帰着とスケジュールの論証はP、有限検査はC。
- ランク4の非零成分を許すと、第5ゲートで二つめの方向が戻る明示例がある（成分ランク6・4・6）。別の本質7入力・3出力例では、1成分だけランク4、残り6成分はランク6で、一般・全二次とも最適6。残る方針は、低ランク成分を使って第2帰還を許した履歴で、第3帰還を共有できるか調べること。
- `./research/mul5/seven-input-lifts/verify.sh` 全体32.4秒。Lean宣言 `SevenInputLifts.circuits_correct`、`cancellation` の公理は `[propext]`、`nonzero_cubic` は `[propext, Quot.sound]`。条件付き転送全体の Lean 形式化と、任意の7入力・3出力の値は未決。[主張・水準](seven-input-lifts/CLAIMS.md)

## 2026-11-29 03:28–03:36 JST | 一つでも最適6の切片を持つ全三つ組への帰結

- 6入力の被覆を極化行列の合同変換から再検査。1,328終端旗の144代表中、5積以下の構成が無い候補は8代表に収まる。二次の出力部分が従属な切片も、各2次元旗が5積以下の3次元目標に延びることを検査して含めた。6入力の一般回路下界をこの帰結に仮定する必要はない。
- 先の例外を含む代表以外の7代表について、計2,192個の六積分解を係数証明書にし、各分解の12個の因子トグルから生じる傾きを直接照合。各代表で全262,144通りを6アフィン積で実現した。従って7入力・3出力の一般6以下対二次7以上の反例があれば、どの6次元アフィン超平面でも5アフィン積以下である。
- この必要条件を満たす本質7入力の実例 (163885, 1058023, 196733) も検査した。全127制限に4または5積の係数表があり、全体では一般・全二次の最適値はいずれも6。高次が相殺される一般回路と平坦回路を全128入力で照合した。全体5積の下界は目標を法としたすべての候補平面で確認。7入力 triples 全体での転送を機械検査した範囲は、定ランク条件または切片条件に記載の通り。 [対象専用の draft PR](https://github.com/my-name-is-yu/math/pull/8)

## 2026-11-29 03:36–03:58 JST | 極化根基による下界のカーネル検証

- 例外8代表に対し、三積分解の列挙を使わずに六つのアフィン積を排除する別証明を得た。欠けた非零出力係数を法線とする四つの成分は、それぞれちょうど三つの積を使う。各積の二因子は使用先の二つの根基で零。四根基の和が零なら四根基上のすべてのペアでその積の極化は零だが、目標では指定したペアが1になる。8代表×7候補の全56箇所を別実装で再確認した。
- `SevenInputLifts.Radical.flat_lower_of_radicals` は任意の7入力3出力について、明記した根基条件のもとで任意の6アフィン積回路を排除する。物理的な二因子の定数・可逆でない線形因子・重複・無料のアフィン出力を含む。代表283の `no_six_flat_circuit`、全8代表の `SevenInputLifts.Exceptional.no_six_flat` もカーネルでビルドし、いずれの公理も `[propext, Classical.choice, Quot.sound]`。外部ソルバーやネイティブ判定の公理は使っていない。
- 独立査読は、四つの成分の数え上げ、短い回路の零ゲート埋め、係数の重複、出力でのアフィン補正を確認した。一般の高次ワイヤを含む6ゲート回路への転送は、先の C の検査と P の帰着を併用する。 [Lean 下界](seven-input-lifts/Radical.lean) · [8代表への適用](seven-input-lifts/Exceptional.lean)

- 単独パッケージの最終一括コマンドは110.3秒で終了した。追加した Lean 宣言の公理出力もランナーで照合する。CITATION.cff は CFF 1.2.0 の公式スキーマに適合する。

## 2026-11-29 03:36–04:08 JST | 統合検証と公開単位

- 専用ブランチの `./research/mul5/verify.sh --full` が終了コード0で完走した。固定した依存のローカルキャッシュを使い、53計測区間の合計は1,860秒。Morse の Mul₄ 下界を含む38宣言の公理監査に合格した。開始後に追加した7入力の根基下界は、最終版の単独検証で別途ビルドした。
- 7入力の公開単位 `360a9880e3e47a5cb0768736fadce42535d34aa9` は、研究ブランチ `1438d18607ab2c2f1dbe3044f82600e4e87eca32` と当該ディレクトリ・CI定義が同一。push と draft PR の両方で全検証に合格した。 [PR の検証ログ](https://github.com/my-name-is-yu/math/actions/runs/46178910240/job/141083802208)
- 機械検証で完結する公開単位は、6入力のランク1反例、6入力3出力の全分類、7入力例外8代表の6アフィン積排除である。7入力の一般回路への帰着はP。次に一般7入力で差を探す場合は、127方向すべての超平面制限が5アフィン積以下の三つ組に候補を限定できる。Mul₅ の一般下界は11。リリース版の固定とDOI登録は未実施。

## 2026-11-29 04:29–04:53 JST | 7入力の全切片と5ゲートの二高次履歴

- 主目標を7入力・3独立出力で再開した。二つの成分の根基が非零方向を共有すれば、その方向に沿った傾きは出力の高々1方向で、補空間の回路に1積を追加できる。既知の境界例ではランク4の二成分がベクトル84を共有する。5積を超える切片を持ち得る根基データは、7点の根基次元と7本の直線の共通根基次元を出力変換で同一視すると19型。全く同じデータを持ち、一方だけが高コストの切片を持つ具体例も検証した。
- 6入力の136代表について35,651,584件のラベルつき拡張を同時分解で被覆した。712,704個の切片内シア類のうち707,122個は直接構成、5,570個は別の5積以下の切片を選んで構成、12個は定ランク6の既知の7積例に移る。別実装は余剰行列のランクを使い、直接構成の外にある生の傾き338,816件を一致させた。従って全127方向の切片が5積以下なら全体が6積以下。
- 一般5 ANDで高次ランク2の場合、非冗長な回路の二次核は第一積を含む3次元の目標そのもの。ランクと本質入力数で直ちに閉じない両出生順を再生し、残る11,592空間の5積構成を独立に全128入力で検証した。別セッションで最後の新規座標に関する二つの枝刈りを外しても全件が一致し、配布版でも両方の枝刈りを外した。次は分類の帰着を文章に固定し、意味論的二次回路の下界への独立のLean証明と公開用コマンドを仕上げる。

## 2026-11-29 04:53–05:13 JST | 全分類・意味論的下界・独立照合

- 7入力の三つ組について、一般・全二次・アフィン積の最小値が一致する計算支援証明をまとめた。上界被覆と下界検査を結ぶ一般回路のスケジュール帰着はP。7が必要な三つ組は、例外代表283（係数語920609、18772、4748）を含む1同値類。8代表の相互変換は可逆な入力変換と線形の出力補正だけで足りることをLeanで証明した。例外は全127方向のうち8方向で切片も6積を要する。
- 例外の安定化群は168。ラベルつき7入力の21次元の二次係数空間にある54,900,840,777,134,275個の三次元部分空間のうち、975,297,576,960個が例外軌道にある。安定化群の計算と、固定超平面でチャートごとに傾き数と旗の多重度を掛ける別計算で総数が一致した。
- 任意入力数の `SevenInputLifts.Semantic.flatten`、`lower_to_quadratic` を標準ライブラリだけでカーネル検査した。8例の二次出力を実際の再利用可能な回路と結ぶ `SevenInputLifts.SemanticLower.no_six_semantic` の公理は `[propext, Classical.choice, Quot.sound]`。切片の1積延長 `Semantic.extend_two_radicals` と8代表間の `Orbit.exceptional_one_orbit` は `[propext, Quot.sound]`。SemanticLower追加後の単独一括検証は156.4秒。追加した旗による総数照合も独立実行した。
- 宣言・計算の水準、入力係数・出力マスクの約束、単一コマンドを7入力専用の [draft PR #8](https://github.com/my-name-is-yu/math/pull/8) に集約した。公開用コミットは `d0fd1fcc6f79d7a04e75506b09aa3918e35ec027`。人間による査読・DOI登録は未実施。8入力以上で三出力が分離するかはこの結果の範囲外で、Mul₅ の11・12 ANDの値には変更がない。

## 2026-11-29 05:13–05:39 JST | 根基部分空間が同じ二組と一回の極化判定

- 7本全ての根基が固定座標で点ごとに等しくても、5積を超える超平面の集合は決まらない。三つ組 (3073,4112,33474) と (3073,4112,33282) では、高コストの切片はそれぞれ0方向と2方向。別の二組 (330793,313700,301640) と (920609,18772,4748) では高コストの8方向まで一致し、全体が6積と7積に分かれる。両組とも本質入力は7。
- 全508切片の係数表を両側のアフィン切片で再生した。別セッションは新しいチェッカーを使わずに微分の定数性から根基を決定し、高コスト18切片を既存の6入力一般回路下界証明書に送った。7本の実際の根基の等しさと7積側の関数は Lean の `RadicalTwins.same_radicals`、`seven_is_exception` でも確認した。公理はともに `[propext, Quot.sound]`。 [専用PRのCI](https://github.com/my-name-is-yu/math/actions/runs/46187120670/job/141109404174)
- 三つの二次形式の極化について、七つの根基ベクトルが三つのベクトル和の式を満たすとき、四根基による下界に現れる七つの極化値が一致する。入力数は任意。異なる二つの本質7入力例ではこれらがすべて0とすべて1。一般の `RadicalFrame.one_star_test` と7入力の物理的な下界 `no_six_from_one_bit` をカーネルで検査した。公開用の単一コマンドへの取り込みと、三つのベクトル和・一つの極化値による直接判定の照合を続ける。
- 専用ワークツリーの `./research/mul5/verify.sh --full` は終了コード0。固定 Morse とローカルの38宣言の公理監査を通過し、53区間の合計2,140秒。実行開始後に加えた7入力の根基証明は別の単独検証で扱った。Mul₅ の一般回路に関する範囲は 11 ≤ MC ≤ 13。

## 2026-11-29 05:39–05:45 JST | 公開単位の最終検証

- 7入力の [draft PR #8](https://github.com/my-name-is-yu/math/pull/8) の確定コミットは `a9ae3628b1e17d0aa4a355ff5af5df41668d85a4`。統合ブランチとのパッケージ・CI定義の差分は空。固定版の `./research/mul5/seven-input-lifts/verify.sh` は186.0秒、終了コード0。push・PRの両CIも成功した。18切片の旧下界への座標変換は配布物に含めた。 [最終CI](https://github.com/my-name-is-yu/math/actions/runs/46187788553/job/141111490921)
- 一つの極化値による6積排除を任意の7入力目標の物理的なアフィン積回路に結んだ `RadicalFrame.no_six_from_one_bit` の公理は `[propext, Classical.choice, Quot.sound]`。任意入力数の `one_star_test` は `[propext, Quot.sound]`。単独判定は既知の4,096代表と例外の168出力基底で照合済み。奇数次元での定ランク交代形式の構成に関する既存の幾何学的研究には Gow–Quinlan がある。ここで検査したのは具体的な回路下界への含意で、著者らの分解定理を前提にしていない。 [Gow–Quinlan v1](https://arxiv.org/abs/0709.0741v1)
- 成果の公表水準は、明示的な根基・極化下界はL、全切片の構成・座標変換はC、一般回路の全分類はCとP。三出力・本質入力8以上の一般転送と、Mul₅ の11または12 ANDの有無は未決。人間の査読・DOI登録は未実施。

### 11月29日 06:30 JST　7積切片から8入力への延長

- 7入力の切片 (920609, 18772, 4748) を固定した。全 2^21 傾きを128個の入力せん断で割り、二つの実際の入出力自己同型で分類した140軌道のそれぞれに7積の係数表が得られた。独立検査器が35,840個の入力点と元の2,097,152傾きの被覆を確認した。7入力の一般下界へのスケジュール帰着は引き続きP。
- 入力数・出力数・積数に依存しない固定切片の延長条件 EightInputLifts.extension_iff を Lean で検査した。上流や Mathlib への依存はない。
- 別の切片を持つ候補として GF(16) 乗算の下位3ビットを調べた。8積の全入力構成があり、独立な全ランク4共通部分の列挙は7アフィン積を排除した。次は一般回路の下界を余次元2の全切片で独立に検査し、公開用の再現コマンドに組み込む。

### 11月29日 06:58 JST　定ランク8の転送、完全 GF(16) 乗算、Mul₅ への応用

- 8入力の3次元目標で全非零成分の極化ランクが8なら、7 AND以下では下界を転送できる計算支援証明を得た。高次ランク1の第4出生は61前置チャートと768件の補正を独立に再検査。第5出生は2,783,360個の因子平面を直接再生した。高次ランク2以上では先頭3ゲートの生の入力次元4・5・6を全て含めた。第5取得は6,216件と61,896件、第6取得は0件。独立な左因子固定法も全依存枝と独立枝の9代表で一致した。一般回路をこの有限検査に落とす文章の証明はP。
- 任意次元の fresh-pair 転送を `EightInputLifts.FreshPairs.transfer` で検査した。全ての二次出力を一つの同コストのアフィン積回路へ移す。公理は `[propext, Classical.choice, Quot.sound]`。先頭3ゲートの依存が作る余次元2以下の制限は `FirstThree.dependent_first_three_of_relation`。上流Morseの依存はない。
- GF(16) 乗算の下位3ビットの一般値8と、完全4ビットの一般値9が計算支援証明の帰結。上界は全256入力のLean宣言。最後の列を消す4→3の帰着 `EightInputLifts.Projection.field_drop_last` はL。一般8下界のスケジュール帰着はPのまま。単独 draft PR #9 を作成し、クリーンCIで一括コマンドを実行中。
- Mul₅ の仮想11 AND回路の最終出力列に新たな必要条件を得た。511非零列のうち66列では、1出力方向を落とした目標を2変数減らすと二次次元が8から6になり、なお完全 GF(16) 乗算が回収できる。GF(16) の上記下界と制限補題に依存する排除。次は他の終端列まで拡張できるかを、既知の小入力下界と集団として照合する。

### 2026-11-29 07:25 JST

- ランク1の量的転送を Lean で完了。実際の2因子が両方とも二次以下で積が高次になるゲートの個数を b とする。`EightInputLifts.RankOneBudget.low_birth_bound` は非零ランク1の k AND から全二次出力に対する共通の k+b−2 アフィン積を与える。`transfer_of_two_low_births` は b≤2 の同コスト転送。`high_count_bound` と `two_high_gates_transfer` は高次出力の個数だけから使える系。重みの3宣言を含む8定理は全て `[propext, Classical.choice, Quot.sound]`。独立セッションが空ディレクトリから3ファイルを3.5秒で再ビルドした。
- `./research/mul5/rank-one-budget/verify.sh`。全64入力の二階差分と Möbius 変換の両方で b=3、ρ=1。全1,024候補ワイヤ空間の独立な下界再生は18秒。したがって k=6, b=3 で上界7が鋭い。自己完結の [draft PR #10](https://github.com/my-name-is-yu/math/pull/10) は push と PR の CI とも成功。8入力の [draft PR #9](https://github.com/my-name-is-yu/math/pull/9) は初版で両 CI が成功し、検査コマンドの終了値の伝播を明示した更新を送った。
- `python3 -B research/mul5/verify_field32_code.py` 約0.7秒。GF(32) へ射影すると非零な31成分がすべて極化ランク10。全1,024入力の13積と、距離5以上の二元 [12,5] 符号候補0件を別々に確認。全二次コスト13の独立な符号証明により、ランク1の11 ANDで b≥4、12 ANDで b≥3。符号の正規化を Lean へ移す作業を開始。上流の一般12排除を仮定しない。
- 11 ANDの最終列66本の障害を別セッションが査読。商の線形性と、制限後の6次元目標から GF(16) の4出力を回収する手順を確認。一般回路の排除は GF(16) の P 下界に条件付き。別の方針として、8次元切片全体で同じ方法が届く上限を直接数え、GF(32) の射影から追加列を検討する。


### 2026-11-29 07:41 JST

- Morse の固定コミットで `lake build +UnrestrictedBooleanMul.N5.Capacity` および `lake build +UnrestrictedBooleanMul.N5.PrefixState` が実際に成功。後者まで1,777ビルド項目。`lake env lean UpstreamCapacity.lean` で容量障害、12可分積の非存在、全二次12 AND 以下の排除の3宣言を確認。全て通常の3公理。TightCircuit/TightSuffix のビルド成功とは区別する。
- 独立な GF(32) 符号証明を物理的な回路まで L に引き上げた。`FieldCode.no_code` は任意の12列から5つのピボットを選ぶ操作と、ソートした残り7列の全拡張を核で検査。深さ0～5の候補数 1,4,13,40,104,0。別の Python 表現での行末尾の候補数は 1,64,1400,10920,21840,0。`FieldCode.Field.pencil_bound` は31非零成分が各5アフィン積以上を要する任意入力数の5出力写像に適用可能。
- `FieldCode.Field.polynomial_quadratic_lower`、`field_quadratic_lower`、`polynomial_rank_one_budget` は各々 `[propext, Classical.choice, Quot.sound]`。全1,024入力への結び付け、全31方向の極化、最終の不等式 k+b≥15 まで検査。完全な再現手順は `./research/mul5/field-code/verify.sh`。[draft PR #11](https://github.com/my-name-is-yu/math/pull/11) は #10 をベースにする。
- 11 AND の最終列について、2出力定理から90本、飽和する二つの極化像の逆交代形式からさらに6本を排除。GF(16) の66本と互いに素で合計162/511、残り349本。 `python3 -B audit/verify_terminal_sets.py` と `c++ -O3 -std=c++20 verify_terminal_pencils.cpp` の独立再生に成功。計算は C、一般下界への適用は文献または GF(16) の文章帰着に条件付き。12 ANDの履歴列挙と全域SATは行っていない。

### 2026-11-29 07:44 JST

別セッションの全切片検査を再実行。10入力の8次元線形切片174,251件のうち目標次元7が53、8が4,614、9が169,584。53件の内訳は行列チャート32件と不均衡切片21件。後者の511スカラー全ての極化ランクは高々6。標準切片の11,811個の4出力空間中、全非零成分が極化ランク8となるのは3個。アフィン平行移動で極化は変化しないので、2次元のランク低下と GF(16) 全積を同時に得る検査は66列で尽きる。数値は C、式によるアフィン切片全体への帰着は P。別の2出力法と合わせた162列の条件付き排除、残り349列は変わらない。 [検査器と条件](FIELD16_SECTION_SCOPE.md)


### 2026-11-29 07:48 JST

- 入出力数・関数次数を問わない出力射影の下界漸化式を `EightInputLifts.OutputFlag.flag_bound` として Lean で検証した。任意の自由射影に関する `project` は無公理、`erase_last` と `flag_bound` は `[propext, Classical.choice, Quot.sound]`。2出力の葉から更に強い結果が出るかも別の計算で調べた。43,435個の葉すべてにアフィン積の上界を構成し、零・全体を含む8,283,458個の部分空間に同じ漸化式を適用しても、下界11に到達できる最終列は96本に限られる。これは証明方法の限界であって残る列の実現可能性を判定しない。
- 再現は `./research/mul5/terminal-flags/verify.sh`。一般の漸化式、数値、文献の仮定を区別した [draft PR #12](https://github.com/my-name-is-yu/math/pull/12) を作成し、#9 上に積んだ。残る方向は、3出力以上の一般下界を葉に使うか、入力制限で高次ワイヤ自体を保持して判定すること。既存の2出力旗の延長や12 ANDの全域SATは必要ない。

### 2026-11-29 08:11 JST・最終レビューの追補

- 物理的11ゲート・高次ランク1に k+b≥15 を適用。少なくとも4発生を選び、どの2発生の実因子4本も16通りが各64入力になる。極化ランク4の目標は12語で66個の対和は異なる。4次の発生はどの余剰でも矛盾。三次の初発生は、従属因子なら低重みの代表へ1積で移せる。独立因子かつ非有効余剰なら有理点の三つの Mul₄ 切片で閉じる。既存の有効類の P2 と合わせると、11 AND の残りは高次ランク2・二次余剰0。ランク1排除全体は P。
- `./research/mul5/four-births/verify.sh` を5.6秒で実行。3つの Lean 宣言、公理のマニフェスト、174,251分解可能形式と169,667生存形、指定履歴の32,768左因子の閉包を検査。二つの別セッションが軽い代表の補正費と制限に必要な仮定を査読。次の形式化対象は従属初発生のシミュレーションと、物理回路から4つの互いに均一な分割を得る帰着。ランク2にはこの4分割の制約を移せない。 [主張の境界](four-births/CLAIMS.md)

### 2026-11-29 19:30 JST・先行研究の追記

- PR #15 で、Obuchi の5出力反例（doi:10.5281/zenodo.24525440、2026-11-25 登録）を知った。M と Q の最初の明示的な分離はこれで、こちらの例はそれを知らずに得た。6 AND 回路と7 AND 二次回路を全64入力で、二次7未満の不可能性を W を含む6次元空間1,023個の全数検査で、独立に再現した。一般5 AND の排除は先方の文章の証明を確認した。
- 二つの5出力写像は入力の可逆線形変換で同値でない。非零31元の交代ランク分布が Obuchi は 2・4・6 がそれぞれ3・16・12、こちらは 2・4 がそれぞれ3・28。
- 続報（doi:10.5281/zenodo.24560511、2026-11-26 登録）は、数え上げにより N≥9 のほぼ全ての双線形写像で qMC/MC ≥ n^0.2075/12 を示す。具体例はない。これで Q/M の非有界性は既知となり、直和の比 7/6 を超える明示的な族が残る問いになる。位置づけの文言を README・NOTES・LITERATURE・CITATION で更新した。
