# Lean 4 形式化の進捗

[MainStatements.lean](MainStatements.lean) の先頭で、第3節の二つの結論を正確な型で確認できる。`System.chi_lt_h_of_absolutelyContinuous` は (6) を、`System.law_singular_of_h_eq_chi` は臨界値での特異性を証明する。(62) の十分方向は残っている。

`System` の入力は `1 < a < b`、`a.Coprime b`、有限個の有理得点、得点上の確率質量関数。重みの型 `PMF` は原資料の有理確率を含む。無限和の法則は可算独立積測度の押し出し。有限和では同じ値に落ちる単語の確率を先に合算し、その確率が同じ独立積測度の周辺分布であることを証明した。密度には可測な非負拡張実数値関数を使う。法則が確率測度なので、その密度の積分は 1 で、ほとんど至る所有限となる。

## 段階別

| 範囲 | カーネル検証済み | 未証明の接続・評価 |
| --- | --- | --- |
| 第1節の純型性・第3節 | 自己相似分解と純型性、(1)–(6) の証明と臨界値での特異性。 | §3.6 の例と判定アルゴリズムは今回の対象外。 |
| 第5–8節 | 衝突エントロピー率の極限と両側評価、`h₂ ≤ h`、固定した間隔を吸収する衝突率、集約済みブロック値列の指数分離。§7 にも使う独立なシフト平均。 | 補題6.1の部分空間定理への帰着、充填数・エントロピー局在、§7 のエントロピー評価と (S)、§8 の正のマスク・小球評価の適用と (8)。 |
| 第13–15節 | シフト平均の修正版、通常窓の違反率の分散評価と相殺、有限 Gibbs 傾斜、期待値の級数からの概収束、可測な条件付き測度の混合による絶対連続性。 | (39)–(42)、通常窓の有限和評価と大区間への集計 (47)、ブロック分布の構成と (P′)、条件付きフーリエ積の評価 (58) および (38a)。 |

第3.1節では任意の有理得点を一括で整数化し、ファイバーの濃度に一様上界 `C` を得た。`System.boundedConcatenationFibers_of_integral_scores` は、得点が整数で `[0,d]` に入る場合の `⌊d/(1-r)⌋+1` を与える。`System.entropy_rate_bounds` にこの定数を代入すると原資料の (1) になる。

## 第3節の証明の対応

| 箇所 | Lean の主要定理 | 証明の構成 |
| --- | --- | --- |
| 第1節 | `System.law_eq_prefix_mixture`、`System.law_pure_type` | 可算独立積から接頭辞と尾部を分解する。ルベーグ分解の特異部分も同じ自己相似式を満たす。同じ全質量を持つ二つの解の特性関数の差を、任意に小さい周波数での差で抑え、一意性を得る。 |
| §3.1 | `System.entropy_rate_bounds`、`System.boundedConcatenationFibers_of_integral_scores` | 共通分母による整数化とファイバーの一様上界から率を評価する。 |
| §3.2 | `System.prefixWord_mutualInformation_eq` | 接頭辞の条件付き法則は有限和の値で決まる。有限和の値に対する事後自己情報量を密度比で書き、同分布な密度の対数の差を切り詰めで消去する。値の等しい単語のファイバー内のエントロピーが観測前後で相殺されるので、接頭辞全体でも (2) が成り立つ。 |
| §3.3 | `System.samePrefixResidue_of_combine_eq`、`System.prefixResidue_entropy_le_rate` | 共通分母で整数化した剰余類は任意の長い有限和から復元できる。密度つき有限分布の対数和不等式で一ブロックの増分を抑え、望遠和と率の極限で (3) を得る。 |
| §3.4 | `System.critical_prefix_separation` | 臨界値では剰余類を識別する条件付きエントロピーがゼロ。正の密度を持つ集合のコンパクト近似と Haar 測度の平行移動評価から、近い二つの異なる剰余類の条件付き密度が正の測度で重なると示す。 |
| §3.5 | `System.prefixSupport_card_matrix`、`System.chi_lt_h_of_absolutelyContinuous` | 有限キャリー、辞書順比較、射影、決定化と補集合で正の重みの最小代表語を認識する。受理語数の整数行列表示と Cayley–Hamilton から得るモニック漸化式に (5) を適用し、(b/a) がその根になることを示す。有理根定理と (1<a)、互いに素性で矛盾する。 |

第3節の結論はリポジトリ内の補題と Mathlib に依存する。§5–8 と §13–15 で用いる引用命題への依存はない。得点に確率ゼロのものが含まれる場合は、受理語を数える箇所で正の重みの得点を取り出す。

## 検証メモの反映

- §14 冒頭の「第5節の仮定」には個別の (P) を含めると強すぎる。検証メモ §1.1 に従い、両ポテンシャルには非負性、周期性、`C²`、原点でゼロ、二次下界を要求し、組に (P′) を要求する。二つの二次下界の定数の小さい方が共通定数になる。`TwoPotentialClaim` は `0 < p < d₀/8` の枝。
- §14.5 のシフト平均にはシフト前に列が固定される仮定が要る。検証メモ §1.2 の二列の有限和を `shift_average_le` にした。
- §15.2 の `p=0` の枝に一段の最大質量だけを使うと、ブロック間の重複を見落とす。集約済み値列の単射性と指数分離を先に使う。衝突確率の冪の等式をこの単射性に接続する作業が残る。
- §6 と §13 の分岐セルの計数には検証メモ §2.1 の充填数法を採用する予定。§14 の極限部分には検証メモ §4 の有限和の代替証明を選んだ。分散評価と相殺を形式化済み。

## 外部定理の依存

Mathlib は `StableMatching` と同じコミット `0df444a360eaa60ab8c11dca51a86af692955474`。Radon–Nikodym、独立積測度、Fekete の補題、Cayley–Hamilton、有理根定理を使用した。

[ExternalResults.lean](RationalSelfSimilarMeasures/ExternalResults.lean) には、Mathlib のソース検索で該当する宣言を確認できなかった引用結果を、明示的な引数として受け取れる命題の形で置いた。次元定理と部分空間定理は原資料で使う設定に特化した。検証済みの証明の依存先は、上記の Mathlib の結果とリポジトリ内で証明した補題。

- §6.1 の有理係数、変数と形式が同数の場合。 [Schlickewei の部分空間定理（Evertse 講義録 Theorem 1.1）](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
- §8.1 の斉次・指数分離の次数 (q) の次元公式と小球評価。 [Shmerkin Theorem 6.2](https://arxiv.org/pdf/1609.07802#page=47)
- §15.3 の固定縮小率・有限個のマスクの全シフトに対する停止経路下界。引用論文の一般のモデルからこの設定への適用手順は検証メモ §5.2 に対応する。 [Shmerkin–Usuki Corollary 5.5、Theorem 6.1](https://arxiv.org/html/2611.00962v1)
- §8.3 と §15.4 の有限測度の特性関数が (L^2) ならその測度は (L^2) 密度を持つという Plancherel の帰結。Mathlib の (L^2) Fourier 変換は既存で、有限測度へのこの帰結を別の命題として記述した。

## 再検証

`lean_miscellaneous_1` 内の `/root/rust-repo/RationalSelfSimilarMeasures` で次を実行する。Lean は `4.33.1`。ローカルでは指定コンテナ内の `StableMatching` の Mathlib キャッシュを再利用した。

```sh
lake build
lake env lean MainStatements.lean
lake env lean VerifyAxioms.lean
```

`VerifyAxioms.lean` は証明済みの段階ごとの主要定理に対し `#print axioms` を実行する。
