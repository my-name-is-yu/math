# 依存関係と確認水準

上流は Gregory Morse の固定コミット `68dede67a4fdc23325bb0a6ecafb084777d4cefe`。Lean 4.35.0-rc3 のコンパイラコミットは `470d5ce1400764999581fd26d5d72b00d990b0f4`。Mathlib は `c55e6e786f49471c72fbddbec5415808896aec1e` で、間接依存も上流の `lake-manifest.json` の SHA-256 を照合して固定する。下の表は本文とローカル定理が直接使う上流の結果を載せる。展開した公理の推移的閉包は `#print axioms` で検査する。 [固定ソース](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe) · [公理の検査](check_axioms.py)

| 水準 | 上流の宣言・資料 | このリポジトリでの役割 |
| --- | --- | --- |
| 手元でビルド | `N5.five_formula`, `N5.five_computes`, `N5.mul_five_upper` | 13 AND 上界。独立の真理値表検査も実行。 |
| 手元でビルド | `mc_mul_three` | Mul₃ の回帰検査。 |
| 手元でビルド | `Circuit.eraseGate`, `Circuit.finalWire_le_eraseGate`, `exists_minimalCircuit_all_nonredundant`, `mc_eq_of_lower_upper` | アフィン制限と非冗長化。修正は `Circuit.oldPrefix_le_erasedPrefix` の可視性1か所。 |
| 手元でビルド | `N4.finalWire_finrank_le_affine_add`, `N4.circuitFlag_finrank`, `N4.wireSpace_mono`, `N4.wireSpace_zero`, `N4.wireSpace_succ` | 余裕補題、最初の AND を使う転送、接頭部と最終余剰。 |
| 手元でビルド | `N4.affine_le_quadraticANFSpace`, `N4.affine_coeff_zero_of_two_le`, `N4.DegreeLE.mul`, `evalLinearEquiv`, `quadraticProjection_kills_affine` | 次数の判定、入力制限と二次射影。 |
| 手元でビルド | `N5.fiveTargetProjection_Mul`, `N5.fiveTargetProjection_kills_affine`, `N5.mulTarget_five_finrank` | Mul₅ の目標がアフィンを法として次元9。 |
| 手元でビルド | `N4.anf_mul_self`, `N4.absorption_of_eq`, `N4.QuadraticCode.minimum_weight`, `N4.QuadraticCode.minimum_word_factor`, `N4.QuadraticCode.factor_of_vanishes` | ブール環の冪等性と二次 Reed–Muller コード。 |
| 手元でビルド | `quadraticProjection_mul_of_affine`, `quadraticProjection_X_mul_X'`, `squarefreeWedge_pair`, `N4.finalWire_finrank_le_affine_add`, `mc_eq_of_lower_upper` | 反例の厳密値の追加形式化で、係数証明書を ANF 回路モデルへ移す。Morse の Mul₄・Mul₅ の下界は使わない。 |
| 手元でビルドした抽出 | `N5.quadratic_product_projection_alternative_ten` | `QuadraticFlattening.lean` の積の補題までをソースから取り出し、接頭部と容量への import を外して検査。ローカルの `quadratic_prefix_contained` に使用。 |
| 手元でビルド | `N4.no_eight_gate_circuit`, `N4.mul_four_lower`, `N4.mc_mul_four` | 42有効クラスの制限による排除と、一般 Mul₅ 下界11の導出で使う。`lake build +UnrestrictedBooleanMul.N4.Main` と公理監査が成功。 |
| ソースのみ | `N5.tight_minimal_mul_five_gate_cases`, `N5.exists_tight_minimal_mul_five`, `N5.final_defect_eq_sub_nine_of_nonredundant`, `N5.lastQuadraticPrefix_defect_lt_final` | サイズ11/12/13への帰着、台帳。必要なサイズと台帳はローカルの Lean で別証明。 |
| ソースのみ | `N5.flagDefectRank_eq_quadratic_add_high`, `N5.elevenGate_final_oneHigh_of_lastQuadratic_defect_one`, `N5.twelveGate_final_oneHigh_of_lastQuadratic_defect_two` | 二種類の余剰と接尾部。11の最終分解に必要な含意はローカルで証明。12の接尾部は利用範囲外。 |
| 手元でビルド | `N5.capacity_obstruction`, `N5.no_twelve_decomposable_span`, `N5.no_all_quadratic_circuit_le_twelve` | 固定ソースの `lake build +UnrestrictedBooleanMul.N5.PrefixState` が成功。全二次12 AND 以下を排除する。 [公理監査](UpstreamCapacity.lean) |
| ソースのみ | `N5.no_circuit_of_final_defect_le_one`, `N5.retainedQuadraticProduct_decomposable`, `N5.not_firstOrderSaturation` | 公開資料の範囲と反例を照合。 |
| 論文のみ | Mirwald–Schnorr (1992) §3 定理3.5–3.6、§4の最終定理 | 二次形式1本と2本について一般回路から1段二次回路へ転送。6入力・4 ANDの記述で、目標次元2以下に限って引用。 |
| 論文のみ | Boyar–Find (2018) §4 | 中間値を次数2以下に制限しても最適値を保つかという問い。 |

固定の上流を無改変でビルドすると `CircuitPruning.lean:64–65` の private 宣言参照で停止する。配布する可視性パッチ適用後は `CircuitPruning` をビルドできる。TightCircuit/TightSuffix は別の依存元 `N5/E2/LowSetGeometry.lean` にある `pq0` 等の可視性エラーで停止する。これらのモジュール全体のビルド成功は確認できていない。ローカルの代替は `Mul5Ledger.lean`、`Mul5RestrictionReduction.lean`、`QuadraticPrefixProjection.lean`。上流の積の補題を取り出した際に保持したライセンスは [LICENSE-MORSE](LICENSE-MORSE)。

Morse の Mul₄ 論文では、有理点の初期化、四次シードを落とす制限、三次シードを一次ジェットに戻す議論、第2フィードバックの排除が構造部分に当たる。在庫表の一部は `N4.QuarticAllPairs` の `decide` でカーネル検査される。別添 C++ と Python は回帰検査で、最終 Lean 宣言はその出力を読み込まない。固定コミットの Mul₅ 向け CI が掲げる範囲は二次容量、全二次12の排除、13の上界。履歴を捨てた容量再開は修復記録が撤回し、一般12 AND は未決としている。 [Mul₄ 論文](https://arxiv.org/abs/2608.30238v1) · [N5 CI 範囲](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/n5/CI_SCOPE.md) · [修復記録](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/68dede67a4fdc23325bb0a6ecafb084777d4cefe/n5/PROOF_REPAIR.md)

二次3形式の文献状況と GF(8) の値に付していた二次資料の2件は削除した。前者は原論文の問いを引用し、後者はこのリポジトリで個別に計算を再現する。 [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find](https://doi.org/10.1016/j.tcs.2018.02.023)

## 独立査読

別セッションで、誤りを仮定してから有効クラス、吸収、軌道の三箇所を再実装した。公開した検査は探索コードを読み込まない。

- 非零で分解可能な代表がある171,900類のうち、有理目標空間 R で同一視しても分解可能な代表が2つ以上残る類が43個。192の制限はうち42個を消す。これは余剰の消滅の集計で、一般回路の AND 下界への含意は Mul₄ の9下界を使う。 [独立検査](audit/audit_effective.py)
- 18個の吸収因子、四次候補に対する378個の五次非消滅、288の三次チャート、130,320件の実現可能なパラメータ組を独立に再現した。元の検査は四次非消滅と戻った二次形式の容量への所属を直接検査していなかった。追加検査で両方を確認した。 [独立検査](audit/audit_feedback.py)
- 2,196補正類と全8,784代入辺から83軌道を確認した。元の検査が真理値表で照合したのは代表の辺だった。独立検査は全辺を照合し、補正の吸収には P* が生まれた後の二次容量が必要であることも確認した。実際の入力代入は出生順を保存する。補正による代表の変更で比較する対象は、容量を加えた後の空間である。 [独立検査](audit/audit_feedback.py) · [適用範囲](PSTAR_HISTORIES.md)

リポジトリ外に報告できる候補はビルドの再現ログ、既知の反例の係数表、条件つきの枝の排除である。Morse への連絡は利用者が判断する。

## 7入力・3出力の全分類

7入力の公開単位は固定 Lean 標準ライブラリだけでビルドできる。6入力分類からは144個の上界回路と旗の変換表を借り、収録した表の被覆を毎回検査する。6入力下界や Morse の宣言を仮定せず、5積を超える8切片のアフィン積下界を直接検査する。先行する定ランク6の場合のCの履歴検査とPの帰着は、新しい全分類でも一般6 ANDの排除に使う。全二次回路の下界は `SevenInputLifts.SemanticLower.no_six_semantic` として独立にLeanで確認した。 [先行6入力版](https://github.com/my-name-is-yu/math/tree/619326009f4fabcc6330f9273a15c6d6087fd660/research/mul5/triple-transfer) · [定ランク6の固定版](https://github.com/my-name-is-yu/math/tree/360a9880e3e47a5cb0768736fadce42535d34aa9/research/mul5/seven-input-lifts)

独立なAI査読では、傾き行列の剰余ランクを使った実装で35,651,584件すべてを再計算し、5,582件の変換を極化行列の合同として検査した。確認中に、入力ファイルの傾きが18ビットを超えると余分な上位ビットを読み落とせる箇所が見つかり、範囲チェックを追加した。履歴の最後に現れる新規座標に関する枝刈りも外し、両方の方式で同じ11,592空間を再現した。配布版は新規因子の全非線形補正を残す。 [独立検査](seven-input-lifts/local-cover/audit_slopes.cpp) · [一般回路からの帰着](seven-input-lifts/local-cover/PROOF.md)


## ランク1の定理と8入力の分岐

量的なランク1転送定理は Lean の標準ライブラリと同梱した意味論的回路モデルだけを使う。独立セッションが空ディレクトリから3モジュールをビルドし、8個の新しい定理の公理を照合した。実ゲートの因子を Möbius 変換と全二階差分で別々に分類し、6対7の例が b=3 となることを確認した。 [コードと公理](rank-one-budget/CLAIMS.md)

8入力の固定切片の7積上界は独立。一般の7積下界に使う7入力の定理だけが先行する当リポジトリの C/P 結果に依存する。GF(16) の議論はこの7入力分類にも Morse にも依存しない。物理的なゲートの順序から有限チャートへの網羅的な帰着は文章による。Mul₅ の66最終列の排除は GF(16) のこの下界に依存する。GF(32) の符号による全二次下界は独立。 [8入力の主張一覧](eight-input-lifts/CLAIMS.md) · [GF(32)](FIELD32.md)


11月29日07:35 JSTに固定された `N5.PrefixState` までの1,777ビルド項目が完了した。`capacity_obstruction`、`no_twelve_decomposable_span`、`no_all_quadratic_circuit_le_twelve` の出力は3宣言とも `[propext, Classical.choice, Quot.sound]`。これらを使わない独立な二元符号の下界も Lean で完結した。物理的回路から符号を取り出す `FieldCode.output_code` と、任意の12列に対する `FieldCode.no_code` により正規化の網羅性まで検査する。 [符号の全宣言](field-code/CLAIMS.md)

独立した査読セッションが GF(32) のコード下界を再確認し、二本の形式でランクが飽和する場合の逆交代形式の制約を追加した。表を共有しない別実装で、6本の追加列それぞれに対する8次元空間の全ての部分空間を列挙した。96列には Mirwald–Schnorr の二形式定理を文献として使い、別の66列には当リポジトリの GF(16) の文章証明を使う。 [6列の直接検査](verify_terminal_pencils.cpp) · [適用範囲](FIELD_TERMINALS.md)

8次元切片の再査読では174,251個を重複なく生成した。目標次元7の53切片中32個は通常の行列式チャートであり、残る21個の全511スカラー方向の極化ランクは高々6。標準切片の全11,811出力4空間から、全15方向が非退化なものは既約四次式の3剰余のみと確認した。GF(16) のコストに関する仮定を使う前の検査である。 [証明と検査器](FIELD16_SECTION_SCOPE.md)

## 11 AND での4回の発生

四次分岐の排除には独立の GF(32) コード下界とランク1のシミュレーションを用いる。非有効余剰の三次分岐にはビルド済みの Mul₄ 下界と局所の制限補題、有効余剰には既存の P2 を使う。有限数値は二つの実装で一致した。五ゲート例は1セッションが真理値表と独立な ANF 積で閉包を確認した。最初の検査器は観測数を表示するだけだったため、0個を必須とするアサーションを追加した。別セッションが三次の低重み補正には平坦側で1積を支払う必要があることを確認した。 [新しい検査単位](four-births/CLAIMS.md)
