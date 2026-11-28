# 二次 XOR–AND 回路の下界転送と Mul₅

**6入力・5出力の二次写像で、一般 XOR–AND 回路は6 AND、全ワイヤが二次以下の回路は7 ANDを要する。** 6 ANDの回路の高次ランクは1。ランク1の転送予想と Boyar–Find の一般の問いに対する反例である。係数表、Lean の真理値表検査、独立下界検査を単独で実行できる。回路モデルでの厳密値の Lean 証明も収録した。 [反例の公開単位](transfer-gap/README.md) · [反例の主張一覧](transfer-gap/CLAIMS.md) · [回路モデルの Lean 証明](GapCircuitExact.lean)

五項二進多項式乗算については、一般回路の **11 ≤ MC(Mul₅) ≤ 13** を Lean で確認した。13 ANDの構成を全1,024入力でも照合した。有効な二次余剰を持つ11 ANDの枝には、確認済みの上流下界と有限検査を組み合わせた排除がある。全枝の排除と12 AND以下の構成の有無は未決である。 [全体の主張一覧](CLAIMS.md) · [依存関係と独立査読](DEPENDENCIES.md)

## 再現

Bash、Git、Python 3.10以上、C++20コンパイラ、Lean 4.35.0-rc3を使用する。初回は固定された Morse のリポジトリとその依存を取得する。上流の SHA、Lean コンパイラコミット、依存ロックのハッシュを確認し、可視性の互換パッチ1か所を作業コピーに適用する。

```sh
./research/mul5/verify.sh --full
```

既定の `--core` は反例と主要な有限検査・Lean補題を実行する。`--full` は追加の固定履歴、6入力・5ゲートの狭い分岐、Mul₄ の下界とそれを使う Mul₅ の帰着を検証する。初回のライブラリ取得とビルドは環境により延びる。既存の専用の Morse 作業コピーは `MUL5_UPSTREAM` で指定できる。Mathlib のビルド済みキャッシュが揃っている場合は `MUL5_SKIP_CACHE=1` を使える。 `--python-only` は Lean を省くが、C++20 の小規模検査も実行する。独立反例だけの検証は次の通り。

```sh
./research/mul5/transfer-gap/verify.sh
```

## 先行研究と限界

Morse の固定コードから13 ANDの係数、ブール ANF、回路と制限に関する基本型、Mul₄ の下界を借りた。局所ワイヤ空間の閉包と二次写像の転送反例はこのリポジトリの成果である。二次形式1本・2本の転送は Mirwald–Schnorr の結果。二次回路の意味と一般の問いは Boyar–Find の定義に従った。 [Morse 固定ソース](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe) · [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find](https://doi.org/10.1016/j.tcs.2018.02.023)

成果はAIを使って得たもので、人間による査読を経ていない。Lean の定理、有限検査、手書きの帰着は確認水準を個別に記録した。 [CLAIMS.md](CLAIMS.md) · [RESULTS.md](RESULTS.md) · [MIT License](LICENSE) · [上流のライセンス](LICENSE-MORSE) · [引用情報](CITATION.cff)

## 公開単位

| 単位 | 公開前の残作業 |
| --- | --- |
| 6入力の反例と独立検証器 | 単独 draft PR の対象。ローカルとクリーン CI で検証済み。アーカイブ対象コミットと著者表記の最終確認、DOI登録とメタデータへの反映は半日程度。 |
| 小入力の網羅結果と GF(8) | GF(8) の全入力と63制限に対する独立証明書は収録済み。小入力の一般回路から正規形への橋を機械検査に上げ、分けて公開する場合は1〜3日程度。 |
| Mul₅ の固定分岐 | 42クラスと固定 (P_*) 空間の数値部分は個別に再現可能。回路から後続チャートへの帰着全体の形式化に1〜2週程度の見積もり。単独の Mul₅=13 の証明としての公表は未決。 |
