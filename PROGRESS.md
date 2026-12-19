# Lean 4 形式化の進捗

読解の入口は [MainStatements.lean](MainStatements.lean)。原資料と検証メモの式番号を使う。

| 範囲 | カーネル検証済み | 残り |
| --- | --- | --- |
| 第3節 | 有限和の Shannon エントロピーの劣加法性と率の極限。無限和の法則と密度の存在の定義。密度の存在と絶対連続性の同値。有限和の質量と無限 IID 過程の周辺分布の一致。§3.3 の有限和の一致から従う合同式。 | (1) の定量的下界、剰余類の確率論的な利用と (2)–(6)。 |
| 第5–8節 | 衝突確率の優乗法性と次数 2 のエントロピー率の極限。間隔を空けた集約済みブロック値列の単射性。 | 第5節の定量的上界、(P) から (S) への推論、(8)。 |
| 第13–15節 | §15.2 の集約済みブロック値列の単射性。 | (39)–(42)、(47)、(P′)、(58)、(38a)。 |

## 定義と入力

`System` は `1 < a < b` かつ `a.Coprime b`、有限集合 `scores : Finset ℚ`、その上の確率質量関数 `weights` を持つ。原資料の有理確率を含むよう重みを `PMF` で表現した。法則は Mathlib の可算独立積測度を無限級数で押し出したもの。有限和のエントロピーでは同じ値に落ちる単語の確率を先に合算する。密度の型には非負拡張実数を使い、有限測度なので Radon–Nikodym 密度はほとんど至る所有限。

## 外部定理

Mathlib の固定コミット `0df444a360eaa60ab8c11dca51a86af692955474` を調べた。Radon–Nikodym、可算独立積測度、Fekete の補題は既存。次の定理は名前と主題でソースを検索した範囲で見つからなかった。現時点の証明はどれにも依存していない。

- 第6節の Schlickewei の p 進部分空間定理。 [Evertse 講義録 Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
- 第8節の斉次・指数分離の Lᑫ 次元公式。 [Shmerkin Theorem 6.2](https://arxiv.org/pdf/1609.07802#page=47)
- 第15節の一様 Lᑫ スペクトル評価に使う平滑化と下界。 [Shmerkin–Usuki Corollary 5.5、Theorem 6.1](https://arxiv.org/html/2611.00962v1)

## 検証

指定の `lean_miscellaneous_1` 内のリポジトリで `lake build` と `lake env lean MainStatements.lean` を実行する。Lean は `4.33.1`。Mathlib は `StableMatching` と同じ版を固定し、ローカル検証では同コンテナの既存キャッシュを使った。
