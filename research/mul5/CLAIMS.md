# 主張一覧

**L** は Lean カーネル、**C** は再現可能な有限検査、**P** は文章の証明。L と C の再現は `./research/mul5/verify.sh --full`。時刻と所要時間は [RESULTS.md](RESULTS.md) にも記録する。依存定理のビルド水準と、未ビルドの上流モジュールは [DEPENDENCIES.md](DEPENDENCIES.md) に記載する。

## 最小予算と高次ランクによる加法上界

この節の有限結果は `./research/mul5/small-budget/verify.sh` から再生できる。一般の定理には文章の証明が残る。[研究記録](small-budget/README.md)

| ID | 水準 | 主張と検証範囲 |
|---|---|---|
| MIN-5 | P | 任意入力数・出力数で $M\le5$ なら $Q=M$。既知の $M=6,Q=7$ と合わせ、差の生じる最小一般 AND 数は6。二次ワイヤを与えた上でのスカラーの Walsh 展開、ランク1の軽い代表、既存の7座標以下の予算5の定理、下記の8座標の全数検査を使う。[全域の帰着](small-budget/STRUCTURE.md) |
| MIN-8C | C | 5 AND の8座標の二つの正規化したゲート順序は22,320空間と5,020空間を与える。独立実装が網羅を再計算し、全27,340係数表の全出力を各256点で照合。[範囲と表形式](small-budget/CENSUS.md) |
| ADD | P | 高次ランク $r$、$s$ AND の任意の履歴に対して $Q\le s-r+f(r)$。$D_r=(4r+7)(55^{2r}-1)/2$、$f(r)=\binom{D_r}{2}$ と取れる。最小履歴では $Q\le M+f(M-m)$。余裕が有界なら $M\to\infty$ で $Q/M\to1$。既知の直和を $6k$ AND 以下で計算する全ての履歴で $r=\Omega(\log k)$。ランクを固定上限で制限した最小履歴をもつ写像の比の最大値は有限探索で決定可能。[証明と系](small-budget/ADDITIVE.md) |
| LOW-R | P | $r=1$ で $Q\le s+8$、$Q/s\le21/13$。$r\ge2$ で $Q\le r(s-r)-r+2$、さらに $r=2,\ s\ge5$ で $Q\le2s-5$。Mul₅ についてこれらの式だけでは一般下界12は従わない。[証明と適用範囲](small-budget/UPPER.md) |
| LOC-7 | P/C | ランク1の分離履歴では二次以下の二因子から高次を生む全ゲートが共通の6または7線形座標だけに依存する。ランク1の7 AND 履歴で $Q\ge9$ の出力には本質的入力がちょうど7個必要。5座標の全65,536剰余類と、既存6座標表の36該当回路の検査はC、任意入力数への主張はP。[支持の証明と検査](small-budget/SEVEN-GATE-LOCALIZATION.md) |
| LOW-C | C | 局所補題の有限検算。5変数の二次関数65,536個、指定した空間の11,880積、Walsh 展開の256履歴を検査。[検査器](small-budget/upper_check.py) |
| R1-7 | P/C | 入力数を問わず、高次ランク1の7 AND 履歴では全二次読み出しが同時に8積以内。7座標に残る三つの接頭部で指定した辺の数は0、0、5,112、いずれにも三角形はない。先行する返りを使う第3の高次積には48個の可解な条件があり、全解が1積以内で返る。有限計算は独立2実装でC、回路全体への帰着はP。[証明と再現手順](small-budget/constructions/SEVEN-BIRTHS.md) |
| PORT | P | $s$ AND の二因子に直接入る入力線形部分の張る次元が $2s-1$ 以上なら全二次読み出しは $s$ 積以内。本質的入力次元が $2M-1$ 以上の写像には差がない。[最初のゲートを除く証明](small-budget/KERNEL.md) |
| PAIR | P | 二次接頭部の後の全積が接頭部と入力のみに依存する場合、接頭部2積以下で $Q\le s$、3積で $Q\le s+1$。$s\le8$ かつ $r\ge2$ でも $Q\le s+1$。いずれも全二次読み出しについての履歴予算との比較。[証明](small-budget/constructions/PARALLEL.md) |
| PAIR-C | C | 複数の対を使う指定の7入力230,400選択と8入力67,200選択で、8ゲートの高次ランクは2、全二次読み出しは9積以内。全シフト・係数表・部分集合を再検査。[構成と範囲](small-budget/constructions/PARALLEL.md) |
| PAIR-7 | C/P | 指定の7入力族の全230,400選択で $Q-M\le1$、$M/Q\ge6/7$。14,400代表の行置換・出力ランク分布はC、ランク1の7ゲート履歴を含む別回路との比較はP。[証明](small-budget/constructions/PARALLEL.md#comparing-the-optima-for-all-230400-seven-input-selections) · [検査器](small-budget/constructions/verify_seven_profiles.py) |
| PAIR-8 | C/P | 指定の8入力族の全67,200選択で $Q-M\le1$。525代表を検査し、12,288選択は $Q=9$ で本質的入力数8、54,912選択は $Q\le8$（C）。前者全ての $M=8$、および全選択の最適値の比較は LOC-7 と次元勘定によるP。[検査器](small-budget/constructions/verify_eight_covers.py) |
| TWO-HIGH | P/C | 8入力6出力で $M=8,Q=9$。提示した8 AND 回路の高次ランクは2。全256入力の真理値、商空間の全候補、および44,731,051因子平面の検査はC。一般7 AND の排除への帰着はP。[係数表と下界](small-budget/constructions/PARALLEL.md#an-eight-input-map-attaining-the-allowance-at-high-rank-two) |
| NEST | P/C | 既存反例の1〜5入力を独立な二次式で置き換え、補空間に独立な新変数を残すと三次項が生じる。入出力が変数を共有する所定の7・8入力族では二次のまま残る置換は内側の接頭部だけを使う。8入力では順序付きコア13,124,160通りを対象とする。行列階数・マスクの分類はC、一般の混合項と一方向置換への帰着はP。[各族の定義と数](small-budget/constructions/NESTING.md) |
| FEEDBACK | P/C | 既存2履歴の各6ゲートに任意の1 AND を追加して全二次読出しを残す場合、入力を増やしても損は高々1。以前の返りを含めた低次因子の全698,027平面のうち指定高次部分に戻るものは各16。全13個の剰余類の係数表と全651積による検査はC、任意入力数および一般最適値への帰着はP。[証明と厳密値](small-budget/constructions/FEEDBACK.md) |

## 独立検算と直和（2026-11-29）

F は [4出力写像](four-output-gap/README.md)、G は [5出力写像](transfer-gap/PROOF.md)。M は一般の最適値、Q は全ゲートが二次以下での最適値である。この節の独立検査は [再現手順](transfer-followup/README.md) から実行する。P の結論と、その根拠になる有限な C の結果を区別した。

| ID | 水準 | 主張と検証範囲 |
|---|---|---|
| F-1 | C、帰着 L | 提示式から F の M=6、Q=7 を独立再現。64入力、651積、591占有類、生成される133,251平面を検査。6入力の二次ゲート置換は全21,669,376順序対を別方式で再現。任意入力数の帰着は既存の `Semantic.flatten`。[検査](transfer-followup/README.md) |
| DS-F | C/P | F の2コピーの一般上界12、二次上界14を全4,096入力で再生。1コピーの最適な高次方向に関する591空間・1,564,744候補の有限検査は C。2コピーの厳密値 M=12、Q=14 の回路帰着は P。混合行列次元3以下の正規形と、次元4,5で使うグラフ制限の全数検査は C。[一般の下界](transfer-followup/direct/DOUBLE.md) · [二次下界・前半](transfer-followup/direct/CROSS_RANK.md) · [後半](transfer-followup/direct/FOUR-FLAT.md) |
| DS-5G | L/P | G の k コピーの一般6k上界は `G5Blocks.unrestricted_blocks`（L）。独立なブロック上の因子の純粋性補題は `DirectSumGatePurity.separated_product`（L）。一般下界6kへの帰着全体は P。[回路](transfer-followup/direct/kernel/G5Blocks.lean) · [証明](transfer-followup/direct/DIRECT-SUM.md) |
| DS-5Q | L/C | G の k コピーで一般6k上界、意味的二次7k下界、アフィン積7k上界を同じ5k出力に対して一つのカーネル検査で証明。従って Q=7k かつ差は少なくとも k（水準 L、`FiveBlock.quantitative_gap`）。独立な209,216組の有限幾何は C。[最終定理](transfer-followup/direct/kernel/QuantitativeGap.lean) · [有限検査](transfer-followup/direct/verify_direct_sum.py) · [証明](transfer-followup/direct/DIRECT-SUM.md) |
| SHIFT | C/P | 二次接頭部の後に一組の p,q の共通非零高次部分をもつシフト積を置く構成は、全二次読み出しを追加1 AND 以内で同時転送できる。271表・33,979部分集合の有限部分は C、任意次元への帰着は P。元の対で3接頭部出力を保つ32,768部分集合の厳密な分類は C（差1が287）。[一般の族](transfer-followup/shifts/SHIFT-FAMILY.md) · [固定対](transfer-followup/shifts/original/README.md) |
| TR-8 | L/C/P | 新しい2変数の積を非零出力列に加えると一般の最適値は厳密に+1（`PrivatePair.private_pair_lower/upper`、L）。6入力の C の定理と合わせ、固定座標の8入力独立三つ組1,465,702,348,117空間で一致。1,008表を全256入力で検査（C）。一般の固定対の高次相殺回路から取る3出力の同予算転送は P、うち9,553,950通りの有限被覆は C。[範囲](transfer-followup/eight/README.md) |
| MUL-12 | C/P | Mul₅ の目標 U に対し、アフィン積生成空間 A の商次元0,1,2における dim(A∩U) の最大値は3,5,6（独立2方式、C）。9アフィン積と3個の追加ゲート、8アフィン積と同一対の4高次積を持つ12ゲート回路を排除。後者の330空間は C、回路からの帰着は P。高次ランク1の12ゲート回路には二次以下の二因子から高次を生む AND が4個以上必要（P）。[証明・検査](transfer-followup/mul5/MUL5.md) |
| LIT | C/P | 公開回路222件を原係数から検算。二次出力で高次中間値がある26件は同数のアフィン積で実現できる（C）。出力の二次部分の次元 d に対する Q≤⌈d/2⌉M は Mirwald–Schnorr の2出力定理からの系（P）。[原典・調査範囲](transfer-followup/LITERATURE.md) |

## 主結果と検証水準

| ID・水準 | 主張 | 検証 |
| --- | --- | --- |
| RB・L/C | 非零高次ランク1、k AND、二次以下の2因子から高次が生じるゲートを b 個とすると、全二次出力を共通の k+b−2 個以下のアフィン積で計算できる。b≤2 は同コストで転送でき、既存の6対7の例は b=3 で等号。 | 一般定理は L、実履歴の b は独立な2方式による C。[定理・公理・所要時間](rank-one-budget/CLAIMS.md) |
| G8・L/C | 固定7入力代表の全 2,097,152 拡張が7アフィン積で実現できる。新しい2入力座標を各ゲートが独占する回路では、任意次元で全二次出力を一括で転送できる。 | 拡張の係数表と被覆は C、後者は `FreshPairs.transfer` (L)。GF(16)関連の一般下界には P の帰着が残る。[検証範囲](eight-input-lifts/CLAIMS.md) |
| F32・L/C | 各非零スカラー成分が5積以上を要する二次5出力写像は13積以上を要する。GF(32) と Mul₅ の全二次下界13、および Mul₅ のランク1必要条件 k+b≥15 を物理的回路に対して証明。 | 正規化、極化、部分空間と両写像への接続を含め L。13積の独立全入力検査は C。Morse の容量定理を使わない。[全宣言・公理・コマンド](field-code/CLAIMS.md) |
| FLAG・L/C/P | 任意の一般回路について、射影先の下界と最終列を消す射影族から元の下界を導く。Mul₅ にこの漸化式のみを適用し、葉を1・2出力に限れば、最終列の排除は96本を超えない。 | 一般漸化式 `EightInputLifts.OutputFlag.flag_bound` は L。43,435ペンシルの上界の構成・8,283,458部分空間の数値は C。上限の解釈は P。[定理・表・水準](terminal-flags/CLAIMS.md) |
| T96・C/P | GF(32) の一般下界11を用いる90本と、極化像と逆交代形式を用いる追加6本の最終列を排除。66本の4次体族との重なりはなく合計162/511本。 | 90本と有限旗・各ランクの検査は C。96本の一般下界は Mirwald–Schnorr の2出力転送（論文）と文章の帰着を使う。[6本の証明とコマンド](TERMINAL_PENCILS.md) |
| S66・C/P | 10入力の全8次元アフィン切片で、目標次元を8から6以下に下げつつ GF(16) 全積を回収できる最終列は厳密に66本。 | 全174,251線形切片、21非平衡切片の全511極化、11,811部分空間は C。平行移動と線形回収への帰着は P。GF(16) の一般下界には依存しない。[範囲と再現](FIELD16_SECTION_SCOPE.md) |
| T66・C/P | 11ゲートの最終列が満たせない66条件。511本の非零列中、この66列で目標次元を8から6に落としつつ GF(16) 全積を回収できる。 | 16,896入力点・線形回収は C。回路排除には GF(16) の P 下界と Lean の制限補題を使用。[条件と再現](FIELD_TERMINALS.md) |
| G7・C/P | 7入力・3出力の一般・全二次・アフィン積の厳密値は全写像で一致する。7を要する独立な3空間は1同値類。 | 35,651,584件の切片拡張、5ゲート2高次の11,592空間の構成、例外の安定化群はC。任意の一般回路から有限な場合への帰着はP。定ランク6の既証結果を含み、Morseへの依存なし。[証明と有限範囲](seven-input-lifts/local-cover/PROOF.md) |
| G7-R・L/C | 7本の根基が固定座標で全て同じでも、5積を超える超平面の集合は変わり得る。その集合まで同じで全体が6対7となる別の一組も存在する。入力数によらず三つの根基和が成り立つと七つの極化値は一致する。 | 根基の一致と一般の極化補題は `RadicalTwins.same_radicals`、`RadicalFrame.one_star_test` (L)。508切片の構成、18件の一般下界への可逆変換はC。7入力の物理的な6積排除 `RadicalFrame.no_six_from_one_bit` はL。[主張・公理・コマンド](seven-input-lifts/CLAIMS.md) |
| G7-L・L | 任意の入力数・任意の AND 数で、全中間ワイヤが二次以下の回路を同じ AND 数のアフィン積に書き換えられる（新規ではない。Boyar–Find は二つの定義で最小値が一致すると述べ、Obuchi 2026a §6 が任意入力数で証明している。ここでは Lean で形式化した）。二つの成分が共有する根基方向の補空間からは1積で延長できる。8例外は同じ入出力同値類。 | `Semantic.flatten`、`Semantic.lower_to_quadratic`、`Semantic.extend_two_radicals`、`Orbit.exceptional_one_orbit`。8例の全二次6 AND排除は `SemanticLower.no_six_semantic`。独立な Lean 標準ライブラリ版。[完全名・公理出力](seven-input-lifts/CLAIMS.md) |
| G7-R・C | 高コストの6入力切片を持つ場合の根基の符号は19通り。ランクと根基交差が一致し局所条件の真偽が異なる例がある。 | 136代表の5積以下の上界と、残る8代表の5積下界を再検査し全傾きを列挙。[データと検査](seven-input-lifts/local-cover/verify_geometry.py) |
| G3・C | 6入力の全3独立出力の二次写像で一般・全二次の最小値が一致する。 | `./research/mul5/triple-transfer/verify.sh`、約48秒。被覆と係数表を全検証し、全144代表で無制限ワイヤの閉包証明書を独立に検証。上流依存なし。[主張・二高次方向族のL宣言](triple-transfer/CLAIMS.md) |
| G4・C/L | 6入力・4独立出力でも、一般6対全二次7の厳密な差が生じる。この新例の15個の3出力射影は一般・全二次とも5が3件、6が12件。 | 厳密値はC、構成と高次ランク1は `FourOutputGap.both_compute`、`FourOutputGap.same_nonzero_high` でL。上流依存なし。[証明書・検査時間・公理](four-output-gap/CLAIMS.md) |
| G・L/C | 6入力・5出力の二次写像に一般6、全二次7のギャップがあり、一般回路の高次ランクは1。 | `RankOneGapCertificate.mc_gapTarget`、`RankOneGapCertificate.gapTarget_quadratic_exact` が回路モデルで厳密値を証明する。15ビット係数の下界は `no_six_affine_products`、ANF の下界は `no_six_quadratic_circuit` と `no_five_unrestricted_circuit`。独立な高次ランク・係数表検査は [反例の主張一覧](transfer-gap/CLAIMS.md)。 |
| G-P・C | 5出力反例の非零な真部分空間372個では一般と全二次の最小AND数が一致する。3出力は最小3・4・5がそれぞれ1・18・136空間。4出力は最小5・6がそれぞれ3・28空間。 | `python3 -B research/mul5/projections/verify.py`（リポジトリ起点、約1分）。一般回路の閉包証明書と全64入力の構成を照合。上流定理への依存なし。[射影の検査範囲と証明](projections/README.md) |
| L1・L | 一般のワイヤ空間の次元勘定により、二次目標の次元 $m$ と高次ランク $ρ$ の和は AND 数以下。 | `Circuit.quotientRank_add_outputRank_le`。 |
| L2・L | アフィン制限で消えた独立ワイヤ方向を、制限先の AND 下界に加えられる。 | `Circuit.gate_bound_of_affine_restriction`。可視性パッチを当てた固定 Morse の冗長ゲート削除を使用。 |
| L3・L | 二次目標に非アフィンなアフィン積が含まれず、余裕が高々1なら、同コスト以下の全二次回路が存在する。 | `Circuit.quadratic_of_one_spare_no_affine_product`、`quadratic_transfer_one_spare`。 |
| L4・L | 3/8未満の支持率を持つ二次ブール関数は、二つのアフィン関数の積。四つのファイバー指示関数を使う高次ランク1の局所的な組み替えにも、定理として検査済みの条件がある。 | `N4.QuadraticCode.factor_of_weight_lt_three_eighths`、`LocalTransfer.factor_of_weight_lt_three_eighths`、`RankOneFiber.recover_with_light_high`、`RankOneFiber.recover_high_use_from_balanced_partition`。後二者は関数空間の定理で、最初の二定理が重み条件を供給する。 |
| L4a・L | 高次方向が一本に限られ、最初の高次ゲートを得た時点で重み1/4未満の高次代表があれば、AND数を増やさず全二次回路に移せる。 | `LocalTransfer.transfer_with_light_high`。各接頭部の二次空間を維持する。`LocalTransfer.flatten_quadratic_circuit` は、全二次回路を1段のアフィン積に平坦化する。 |
| L5・L | Mul₄ の一般下界は9。Mul₅ の一般回路は少なくとも11 ANDを要し、最小回路は11・12・13のどれか。 | `--full`。固定 Morse の `N4.mc_mul_four`、`N4.mul_four_lower`、ローカルの `LocalMul5.mul_five_ge_eleven`、`LocalMul5.tight_minimum_range`。必要な範囲をローカルで証明し、TightCircuit/TightSuffix への import を避けた。 |
| L6・L | 非冗長な Mul₅ 回路のゲート数は $k=9+e+ρ$。11 ANDで接頭部に二次余剰があり全体に高次があれば、最終組は $(e,ρ)=(1,1)$。純二次接頭部の包含も確認済み。 | `LocalMul5.final_excess`、`LocalMul5.eleven_after_quadratic_defect_one`、`LocalMul5.quadratic_prefix_contained`。接頭部は固定 Morse から取り出した積の補題を使用。 |
| C1・L/C | Morse の13 AND回路は Mul₅ を計算する。 | `N5.five_formula`、`N5.five_computes`、`N5.mul_five_upper`。`python3 -B verify_certificates.py upper`、全1,024入力、1秒未満。 |
| C2・C | Morse の修復反例は同じ三次部分を持つ。返った二次形式の512個の目標平行移動のランク分布は4が8、6が32、8が248、10が224。 | `python3 -B verify_certificates.py return`、1秒未満。係数表から ANF と交代ランクを再現。 |
| C3・C | 有効な余剰43類のうち42類で、192個の線形制限のいずれかがその余剰を消す。 | `python3 -B audit/audit_effective.py` 約2秒。 有効とは、二つの分解可能な代表の差が有理評価積の空間の外にあること。回路の排除には L2 と Mul₄ 下界を使う。 |
| C4・C | (P_*) の即時返りの局所検査では18の吸収因子、288チャート、130,320実現可能パラメータ組。容量追加後の2,196補正類は全8,784代入辺で83軌道にまとまる。 | `python3 -B audit/audit_feedback.py` 約19秒。探索コードと独立。軌道の命題は容量を加えた空間について成立。 |
| C5・C | 二つの指定履歴は二つの余剰方向を全768制限で保ち、指定した最終候補空間における閉包は目標次元4で停止する。一様な超平面高次ランク減少も、指定した別の四次履歴で失敗する。 | `python3 -B verify_certificates.py escapes` 約10〜17秒、`python3 -B verify_hyperplane_drop.py` 1秒未満、全2,046超平面。二高次例の和の式は `two_high_escape_sum` でも検査。 |
| C6・C | 4入力以下の全二次写像の一般回路とアフィン積の最適値が一致。 | `python3 -B verify_small_quadratic.py` 約1秒。全2,825部分空間と、二次になる非自明な二次因子対23,808組を直接検査。 [有限検査からの論証](SLACK_AND_SMALL_CASES.md) |
| C7・C | 6入力・4 AND・目標次元3・高次ランク1の記載の正規形で、221,531個の終端目標を4以下のアフィン積で実現できる。 | `c++ -O3 -std=c++20 verify_small_four_and.cpp -o /tmp/mul5-small && /tmp/mul5-small 6`。実行約6秒。正規形への帰着は下の P1。 |
| C8・C | 6入力・5 AND・高次ランク1で高次が第2 ANDに生まれる二つの正規形から、37,730,438個の4次元目標が到達可能で、全て5以下のアフィン積で実現できる。 | `/tmp/mul5-small 6 --five-early`、約6分（初回版は10分30秒）。目標次元3の部分空間にも同じ上界が従う。正規形への帰着は下の P1。 |
| C9・C | $\mathbb F_2[t]/(t^3+t+1)$ の乗算の一般 AND 数は6。 | `python3 -B verify_field_multiplication.py` 約27秒。全64入力の係数表と、全63線形超平面で各155個の最初の積を調べる閉包証明書。L3 の条件を満たす制限なので、4 ANDなら全二次。 |
| C10・C | 2×2行列積は7アフィン積で全256入力に一致し、7入力になる全255線形超平面の制限には6以上のアフィン積が必要。 | `python3 -B verify_matrix_slices.py` 約1秒。一般回路への帰着は P5。 |

回路モデルの L 宣言について固定版で得た `#print axioms` は次の3件である。完全名は表の名前に `UnrestrictedBooleanMul.` を付けたもの。反例フォルダの真理値表宣言は `[propext]` のみ。下界の内部の有限宣言を含む出力は検証コマンドが再表示する。 [公理の検査一覧](check_axioms.py)

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

## P の箇所と成立条件

| ID | 主張と依存 | P に残る理由 |
| --- | --- | --- |
| P1 | 小入力での純二次接頭部の正規形と、高次が第2・第3 ANDで生まれる因子の同値変形。目標次元が2以下の場合は Mirwald–Schnorr の結果を使う。 | 正規化の一般性の証明は文章。正規形に入った後の全列挙は C7・C8、部分範囲は別実装でも査読。 |
| P2 | Mul₅ の11 ANDで二次余剰1・高次ランク1となる有効類の排除。有効42類は L2 とビルド済みの Mul₄ 下界、残りの (P_*) は L6 と実ゲートの両順序の有限検査を使う。 | 全ゲート履歴から有限チャートへの帰着と、閉包の結合に文章の証明が残る。上流の TightCircuit/TightSuffix は未ビルドで、この結論の必須仮定にはしていない。 [履歴](PSTAR_HISTORIES.md) |
| P3 | 純二次の Mul₅ の11 AND以下は、零剰余の有理3積と、二次余剰平面での容量上界で排除できる。 | `python3 -B verify_quadratic_budget.py` 約2秒と L6 は個別に検証済み。両者の橋は[文章の証明](AFFINE_RESTRICTION.md#純二次の11-and以下に対する独立な容量上界)。上流の全二次12排除は `N5.no_all_quadratic_circuit_le_twelve` を手元でビルドして確認。 |
| P4 | 初めて高次が生じるゲートが第2・第3のランク1回路と、ランク1で5 AND以下の回路は、同コストの全二次回路に移せる。 | 軽い高次代表を得るアフィン正規化と、重み3/8の等号での二積分解が文章の証明。 [証明と残る場合](TRANSFER.md) |
| P5 | 2×2行列積の一般回路の最小値7。 | C10、余裕補題、全二次回路の平坦化と、最初の高次が第2・第3の場合の転送を使う。その早期出生の正規化が P。 [証明](STRUCTURED_CANDIDATES.md) |

## 11 AND での4回の高次発生

L は4値分割の均一性とランク4目標語12本・相異なる差66本。C は指定5ゲートの閉包と、分解可能形式174,251件の三切片検査。非有効余剰を含むランク1回路の排除は P。非有効分岐はビルド済み Mul₄ 下界と局所制限補題、有効分岐は既存の P2 を使う。高次ランク2の排除は未解決。 [宣言・公理・コマンド](four-births/CLAIMS.md)
