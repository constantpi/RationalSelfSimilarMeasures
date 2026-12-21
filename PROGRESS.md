# Lean 4 形式化の進捗

[MainStatements.lean](MainStatements.lean) で、第3節・第5–8節・第13–15節・整数底および全有理縮小率の統合定理の結論を正確な型で確認できる。非整数有理底（`System`：`1 < a < b`）に対しては、`System.chi_lt_h_of_absolutelyContinuous` が (6) を、`System.law_singular_of_h_eq_chi` が臨界値での特異性を、`collisionEntropySufficiency_of_external` が (8) を、`bernoulliConvolution_hasSquareIntegrableDensity_of_rat` と `bernoulli_two_thirds_L2` が有理数 \(r\in(1/2,1)\) および \(r=2/3\) の公平なベルヌーイ畳み込みの \(L^2\) 密度の存在を、さらに第13–15節の完成により `shannonEntropySufficiency_of_external`（(38a)）・`entropyDensityEquivalence_of_external`（(62)）・`absolutelyContinuous_iff_chi_lt_h_of_external`・`singular_iff_h_le_chi_of_external` が \(\mu\ll\mathrm{volume}\iff h>\chi\) および \(\mu\perp\mathrm{volume}\iff h\le\chi\) を証明している。加えて、整数底（`IntegerBaseSystem`：\(r=1/b,\ b\ge 2\)）に対して外部定理を一切使わずに \(h\le\chi\) および \(h=\chi\iff\mu\ll\mathrm{volume}\iff\text{確率密度}\iff L^2\text{密度}\iff L^\infty\text{密度}\)、\(\mu\perp\mathrm{volume}\iff h<\chi\) を証明し、一般モデル `RationalSystem`（全既約有理縮小率 \(0<a<b,\ \gcd(a,b)=1\)）で非整数底の結果と統合した `rational_absolutelyContinuous_iff`・`rational_singular_iff` を完成させた（有限判定アルゴリズムの実装・形式化は対象外）。

`System` の入力は `1 < a < b`、`a.Coprime b`、有限個の有理得点、得点上の確率質量関数。重みの型 `PMF` は原資料の有理確率を含む。無限和の法則は可算独立積測度の押し出し。有限和では同じ値に落ちる単語の確率を先に合算し、その確率が同じ独立積測度の周辺分布であることを証明した。密度には可測な非負拡張実数値関数を使う。法則が確率測度なので、その密度の積分は 1 で、ほとんど至る所有限となる。

## 段階別

| 範囲 | カーネル検証済み | 未証明の接続・評価 |
| --- | --- | --- |
| 第1節の純型性・第3節 | 自己相似分解と純型性、(1)–(6) の証明と臨界値での特異性。 | §3.6 の例と判定アルゴリズムは今回の対象外。 |
| 第5–8節 | 衝突エントロピー率の評価、差分ブロックの最大質量、集約済みブロック値列の指数分離、丸め軌道の恒等式 (9)、補題6.1と式 (10)、候補位置の判定と個数、式 (11)–(12)、残差和 (13) と CRT シフト、エントロピー評価 (14)–(20)、(P) ⇒ (S)、正のマスクの正規化と `Potential` 検証、差分ブロック最大質量 (21)、間引きブロック系の指数分離と Shmerkin 小球評価 (22)、結合・特性関数比較と (P)、(8) `CollisionEntropySufficiency`、公平なベルヌーイ畳み込み（任意の有理数 \(r\in(1/2,1)\) および \(r=2/3\) の \(L^2\) 密度・絶対連続性）。 | **完成**（外部引用定理3件を明示的引数として保持）。 |
| 第13節 | 条件付き自己情報量 \(l_i\) と切り詰め \(l_i^*\)、式 (39)、全 \(\alpha\) 候補和集合の上界 \(O_K(F+1)\)、過去と \(\alpha\) のみからの未来誤差予測分布と同時超過評価 (40)、例外区間と最大互いに素族・最初の候補印・貪欲群分け・重複度評価による多重スケール評価 (43)、良い印の構造 (44) と非空スケール密度、有限充填数 (`FinitePacking.sum_card_dyadic_pairs_le`) と自己区切り二進木＋ずれ接頭語符号・Kraft 不等式によるエントロピー評価 (45)、互いに素ブロックの二項 Chernoff 評価と有限 KL 条件付け不等式による主評価 (42)。 | **完成**（式 (39) のみ `External.SchlickeweiSubspaceTheorem` を明示的引数に取る。式 (40)–(45) は外部引用定理に依存しない）。 |
| 第14節 | 検証メモ §4 の有限和による通常窓評価（補題 (A), (B), (C)）と幅1始点区間のセルエントロピー評価、KL データ処理不等式・環境集約・三項分解と条件付き積連鎖律（(50)–(53)）、第1項情報損失 (54)、第2項丸め費用・二種ポテンシャル重ね合わせ誤差 (55)–(56)、第3項例外窓評価・大区間ごとの最大族の劣加法性 (57)、大区間統合と有限窓長平均、二進位相平均と \(\alpha\) 一括平均による式 (47) および `TwoPotentialClaim`（`twoPotentialClaim_of_subspace`）。 | **完成**（外部引用定理は `External.SchlickeweiSubspaceTheorem` のみ。式 (46), (48), (49) の定常極限・弱収束・エルゴード定理は検証メモ §4 の有限和代替証明により省略）。 |
| 第15節 | §15.1 の式 (58)（共通の正べき \(s\in(0,1)\) によるモーメント級数収束）、§15.2 の有理得点正規化・式 (31) とレニーエントロピー連続性による例外確率減衰（検証メモ §5.1）・ブロック分布と式 (59)–(60)・`p=0` 分岐（検証メモ §1.3）、§15.3 の許容 \(T\)-ブロック評価 (61)・一様指数分離・Shmerkin–Usuki 停止経路下界からの小球評価（検証メモ §5.2）・`TwoPotentialGrowth` `(P′)`、§15.4 の条件付き測度の構成・可測性・混合恒等式・フーリエ積評価・ほとんどすべての環境での \(L^2\) 密度・`absolutelyContinuous_bind` による絶対連続性、および最終定理 `shannonEntropySufficiency_of_external` (38a)・`entropyDensityEquivalence_of_external` (62)・`absolutelyContinuous_iff_chi_lt_h_of_external`・`singular_iff_h_le_chi_of_external`。 | **完成**（既存の外部引用定理 4 件を明示的引数として保持。新たな外部定理の追加なし）。 |
| 整数底（\(r=1/b\)）・全有理縮小率統合 | `HasEssentiallyBoundedDensity` と確率測度の密度階層（\(L^\infty\Rightarrow L^2\Rightarrow\text{密度}\Rightarrow\ll\mathrm{volume}\)）、`IntegerBaseSystem` の劣加法性・Fekete 極限・\(h\le\chi\)・純型性、整数化 \(Y=(c/b)X\) と小数部分 \(Z=\{Y\}\) の \(T_b\)-不変性、区間分割エントロピー \(E_n\) の劣加法性と \(|E_n-H_n|\le C_0\)・\(h=\lim E_n/n=\inf E_n/n\)、最大エントロピー一意性による \(h=\chi\Rightarrow Z\sim\mathrm{Unif}[0,1)\Rightarrow L^\infty\) 密度、密度切り詰めと凹性による \(\mu\ll\mathrm{volume}\Rightarrow h=\chi\)、整数底の同値定理（絶対連続・密度・\(L^2\)・\(L^\infty\)・特異性）と \(r=1/2\) 具体例、一般モデル `RationalSystem` と既存モデルとの厳密な一致、および全有理縮小率の統合定理 `rational_absolutelyContinuous_iff`・`rational_singular_iff`。 | **完成**（整数底の定理群は外部引用定理 0 件。全有理縮小率の統合定理は非整数底の外部定理 4 件のみを明示的引数として保持。有限判定アルゴリズムは対象外）。 |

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

## 第6–8節の証明の対応

| 箇所 | Lean の主要定理 | 到達点 |
| --- | --- | --- |
| §6.1 | `RoundedOrbit.proportional_eventCount_unbounded` | (9) の指数差を部分列で固定または発散させ、固定差の項をまとめて相殺項を除く。残る項から整数ベクトルと一次独立な形式を作り、原始化と素点積の評価を経て部分空間定理を適用する。固定一次関係は `sparse_orbit_relation_trivial` で排除する。全項が相殺される場合は可除性と指数成長率の差で排除する。 |
| §6.1 (10) | `RoundedOrbit.rounded_eventCount_eventually_ge_mul_log` | 補題6.1を `RoundedOrbit.eventCount_eventually_ge_mul_log` に接続した。比例区間と対数下界のどちらにも、始点と丸めパラメータに共通の閾値がある。 |
| §6.2 (11) | `RoundedOrbit.noncandidate_event_log_sum_le`、`FinitePacking.sum_card_le_of_multiscale_pairs`、`RoundedOrbit.rebase_eventWindow` | 候補幅を過去から決定し、整数基準列を引いて補題6.1を適用する。近くに別の印がある窓は有限充填数の差で数え、残りは互いに素な窓として数える。両方を集めて式 (11) の一様評価を得る。 |
| §6.3 (12) | `RoundedOrbit.noncandidate_conditional_entropy_le`、`RoundedOrbit.historyCandidate_card_le` | 過去ごとの質量ベクトルを使い、過去の質量がゼロなら寄与をゼロにする。非零誤差の符号化費用は (11) で抑え、ゼロ誤差の費用は各幅が一つの連続区間で高々二回現れることと逆二乗和で抑える。候補幅の事前判定と個数上界も過去による定式化に接続した。 |
| §7.1 (13)、シフト | `RoundedOrbit.sum_abs_residual_le`、`RoundedOrbit.residual_shiftedStart`、`RoundedOrbit.error_shiftedStart` | CRT でシフトを実現し、開始前の誤差はゼロ、開始後の誤差は元の接頭辞に一致すると示した。 |
| §7.1 (15) | `RoundedOrbit.shifted_sum_entropy_lower` | 全コピーの過去のファイバーを積に分解し、候補が一つ以下なら和と候補外の値から復元する。候補が重なる損失を元の候補集合の独立シフト平均で抑え、候補外の損失に (12) を適用する。切り捨てた末尾の条件付きエントロピーも明示する。 |
| §7.1 (16) | `RoundedOrbit.rounded_orbit_entropy_le_of_growth` | 幅 `β⁻ᵐ` のセルに積分で Gibbs 重みを付ける。振動上界と (P) で重みを評価する。一セルの丸め列を座標ごとの差の和で単射に符号化して、可能な列の数を `m+2` 以下に抑える。 |
| §7.1 (17)、丸め差 | `RoundedOrbit.shifted_residual_interaction_le`、`RoundedOrbit.abs_round_sum_le`、`FiniteInformation.entropy_integer_word_le` | 後方の等比列を補った残差を各始点について先に固定し、独立なシフトの平均で相互作用を抑える。丸め差の点ごとの評価と、整数語の指数重みによる符号化を証明した。 |
| §7.1 (18)–(19) | `RoundedOrbit.roundingDifference_entropy_le`、`RoundedOrbit.shifted_sum_entropy_le_of_growth` | 丸め差を指数重みで符号化する。後方の残差は境界層に入らず、後方の費用和は一様な定数で抑えられる。和を丸めた列と丸め差のエントロピーを足し、独立シフトで平均して (19) を得る。 |
| §7.1 (14) | `RoundedOrbit.local_error_entropy_le` | (15) と (19) に、許容誤差と尾部の割合、候補幅、指数、長さの順で閾値を選んで適用する。コピー数は原資料の床関数を用いる。境界費用の係数は `ν` で、小さい長さは有限アルファベットで吸収する。 |
| §7.2 の平均評価 | `RoundedOrbit.exists_rounding_with_boundaryCount_le`、`volume_dyadic_tail_le` | 丸め境界を長さ `2η` 以下の区間で覆い、二次下界を使って有限分布に共通の丸めパラメータを選ぶ。最後の残差の費用は加法定数で処理する。右端から測った一つの位置について、尾部に含まれる位相の測度を `log₂(1+2τ)` で抑える。 |
| §7.2 (20) | `RoundedOrbit.window_error_entropy_le`、`RoundedOrbit.floor_entropy_le_of_growth` | 過去で条件付けた (14) を二進区間に足す。区間数を対数で抑え、端点の残差は高々二重に数える。位相平均で尾部のエントロピーを、丸めパラメータの平均で境界費用を、二次下界で誤差数を制御する。任意の有限法則について通常の床関数のエントロピーを評価する。 |
| §7.3 (S) | `singlePotentialClaim_of_subspace` | セル代表点の分布に (20) を適用し、Gibbs 重みで積分の多項式上界を得る。§6.1 から (10) を導き、費用の一様下界と追加指数で級数を収束させる。外部定理の引数は `External.SchlickeweiSubspaceTheorem` 一つ。 |
| §8.1（正規化・マスク） | `System.affineScores_h₂`、`System.two_le_card_positiveScores`、`System.normDiffIntSet_gcd_eq_one`、`System.maskedDigitPotential_potential`、`System.charFun_maskedDiffPMF` | 正の確率を持つ得点の差を共通分母で整数化し、最大公約数で割って正規化した。`h₂ > χ` から正の確率得点が 2 個以上あることを導き、\(2\pi\lambda\) の周波数変換を施した `maskedDigitPotential` が `Potential` の全 5 条件を満たすことを証明した（二次下界は \(1-\cos(2\pi k t)=2\sin^2(\pi k t)\)、\(\gcd=1\) による非整数点での正値性、およびコンパクト性から直接導出）。 |
| §8.1（(21)・(22)） | `System.prefixDifferenceMass_le_collisionProbability`、`System.prefixDifferenceMass_zero`、`System.diffBlockMass_zero`、`System.exists_gap_length_mask`、`System.diffBlock_uniformExponentialSeparation`、`System.diffBlock_smallBall` | \(\delta=0\) のブロック質量を `prefixDifferenceMass` に接続し、\(Q_\ell\) で抑えた。直径条件から隙間 \(g\) を選び、十分大きい \(\ell\ge 1\) で \(Q_\ell < r^{\ell+g}\)、有限個の連続性から十分小さい \(\delta\in(0,1)\) で (21) を得た。集約済みブロック値列に `blockSum_exponential_separation` を適用して `External.UniformExponentialSeparation` を証明し、`External.ShmerkinSmallBallBound` から任意の \(\alpha\in(0,1)\) に対する小球評価 (22) を導いた。 |
| §8.2（(P)） | `System.abs_thinnedSeries_sub_partial_le`、`System.map_thinnedSeries_eq_seriesLaw`、`scaled_smallBall_of_coupling`、`gaussian_moment_le_of_smallBall`、`singlePotentialGrowth_of_smallBall_comparison`、`System.maskedDigitPotential_singlePotentialGrowth` | 同じ IID 差分桁空間上で間引き無限和と長さ \(m\) 部分和を結合し、無限和の押し出し測度が `External.seriesLaw` に一致することと尾部誤差 \(O(r^m)\) を証明した（\(m\) が \(\ell+g\) の倍数でない不完全ブロックを含む）。マスク積の単調性と特性関数の実数値・非負性から `singlePotentialGrowth_of_smallBall_comparison` に接続し、構成したポテンシャルに対する (P) を証明した。 |
| §8.3（(8)） | `prod_le_exp_maskCost`、`System.hasSquareIntegrableDensity_of_maskedDigitSummability`、`HasSquareIntegrableDensity.absolutelyContinuous`、`collisionEntropySufficiency_of_external` | 構成したポテンシャルの `Potential` と (P) を `singlePotentialClaim_of_subspace` に渡して (S) を得て、`hasSquareIntegrableDensity_of_maskedDigitSummability` により `CollisionEntropySufficiency` を証明した。外部定理は `External.SchlickeweiSubspaceTheorem`、`External.ShmerkinSmallBallBound`、`External.FiniteMeasureFourierCriterion` の 3 引数のみ。 |
| §8.4（ベルヌーイ畳み込み） | `bernoulliConvolution`、`bernoulliTwoThirds`、`fairBernoulliSystem_law`、`fairBernoulliSystem_prefixSum_injective`、`fairBernoulliSystem_collisionProbability`、`fairBernoulliSystem_h₂`、`fairBernoulliSystem_chi_lt_h₂`、`bernoulliConvolution_hasSquareIntegrableDensity_of_rat`、`bernoulli_two_thirds_L2`、`bernoulli_two_thirds_absolutelyContinuous` | \(\{0,1\}\) 上の一様分布の `System` が `bernoulliConvolution` と一致することを証明した。分母を払って \(b\) を法とする帰納法で `prefixSum` の単射性を示し、\(Q_n=2^{-n}\)、\(h_2=\log 2\) を計算した。任意の有理数 \(r\in(1/2,1)\) が既約分数 \(a/b\) で \(1<a<b<2a\) を満たすことから \(L^2\) 密度の存在を導き、特に \(r=2/3\) について `bernoulli_two_thirds_L2` と `bernoulli_two_thirds_absolutelyContinuous` を証明した。 |

`SinglePotentialClaim`、`CollisionEntropySufficiency`、および第8.4節のベルヌーイ畳み込みの定理をすべて証明済み。第13–15節の主張への依存は加えていない。§8.3 では Mathlib の特性関数の周波数規約を採用し、正の定数 \(2\pi\lambda\) による周波数の拡大縮小を明示した。

第6節の主定理はすべて証明済み。§6.1、(10)、(11)、(12) の引用定理の引数は `External.SchlickeweiSubspaceTheorem` 一つ。予測分布は実際の非零誤差を含む共通の有限整数範囲を使う。原資料の定義のうち `runStart`、`runCutoff`、`candidateWidth` の意味はそのまま。

## 第13節の証明の対応

| 箇所・式 | モジュール | Lean の主要定理 | 到達点・証明の構成 |
| --- | --- | --- | --- |
| §13.1（(39)） | `Section13SelfInfo.lean` | `RoundedOrbit.selfInfo`、`RoundedOrbit.truncSelfInfo`、`RoundedOrbit.allAlphaCandidates_card_le`、`RoundedOrbit.truncSelfInfo_loss_le_of_alpha`、`RoundedOrbit.truncSelfInfo_loss_le` | 任意の有限同時分布 \((I,p,x,\mathrm{env})\) に対し、環境 \(\mathrm{env}\) を入れずに過去 \((\alpha,y_0,e_0,\dots,e_{i-1})\) のみで条件付けた自己情報量 \(l_i\) と候補位置での切り詰め \(l_i^*=\mathbf{1}_{\text{cand}}\min(l_i,B)\) を定義。第6.3節の式 (12)（`noncandidate_conditional_entropy_le`）と有限アルファベット上限から (39) を \(\alpha\) ごとおよび \(\alpha\in[1/3,2/3]\) 平均で証明。全 \(\alpha\) にわたる候補の和集合濃度 \(O_K(F+1)\) を証明。 |
| §13.2（(40)） | `Section13Prediction.lean` | `RoundedOrbit.futurePred`、`RoundedOrbit.predExcess`、`RoundedOrbit.alphaAvg_boundaryNearCount_le`、`RoundedOrbit.truncSelfInfo_window_pointwise_le`、`RoundedOrbit.truncSelfInfo_window_le` | 過去と \(\alpha\) のみから \([t,t+AR)\) の誤差列に対する劣確率予測分布 `futurePred` を構成（後続列は積分布 `tailPred`、式 (9) 合同式による \(y_{t+R}\) 候補 `midCand` は高々2個、前半列は有理点証人による可測な候補集合 `headCand`）。実現 \(x\) に依存する丸め境界数 `boundaryNearCount` は列数の上界 \(1+Z_{t,s}\) のみに使用。超過 \(U_{t,s}=U^1_{t,s}+U^2_{t,s}\) を全 \((t,s)\) 同時定義し、\(\max(\log r-\tau,0)\le r e^{-\tau}\) と全 \(\alpha\) 候補和集合・\(\mathbb{E}_\alpha[Z_{t,s}]\le 12/(\beta-1)\) から \(\mathbb{E}\sum_{t,s}U_{t,s}\le C_K K_n\) を証明。 |
| §13.3（(41)・(43)） | `Section13Marks.lean` | `RoundedOrbit.maxExceptionFamily`、`RoundedOrbit.markSet`、`RoundedOrbit.sum_truncSelfInfo_ge_of_markSubset`、`RoundedOrbit.empty_scale_harmonic_pointwise_le`、`RoundedOrbit.expected_empty_scale_harmonic_le` | 環境例外割合 \(\ge d\) と切り詰め自己情報量和 \(\ge\delta L\) (41) を満たす最大互いに素族 `maxExceptionFamily` を決定論的に選び、各区間の最初の候補位置を印 `markSet` とする。左からの貪欲群分け `greedyCenters` と最左アンカー `leftAnchor` により、検証メモ §2.2 のとおり \(\max(|G(c)|,m_c(s))\) で (40) の左辺を下から抑え、\(C_*=2C\) で対数項を吸収。右窓 \([t(c)+R,t(c)+AR)\) の重複度 \(\le\lfloor\log_2(16A)\rfloor+1\) と \((c,s)\mapsto(t(c),s)\) の単射性から (43) を証明。 |
| §13.3（(44)） | `Section13GoodMarks.lean` | `RoundedOrbit.goodMarks`、`RoundedOrbit.badMarks`、`RoundedOrbit.expected_badMarks_le`、`RoundedOrbit.goodMark_neighborCount_ge`、`RoundedOrbit.goodMark_nonempty_scales_ge` | (43) から Markov 不等式で除外印数の期待値を \((C_{43}/J)K_n/L\) で抑え、良い印に対し除外前の印集合 \(P\) で測った空スケール・近傍数を用いて、最小反例による帰納法で \(L\ge L_1(A,\delta,C_*,J)\) における式 (44) および \(s\ge S_{\mathrm{base}}\) での非空スケール密度 \(\ge c_J s\) を証明。 |
| §13.3（(45)） | `Section13GoodMarks.lean` | `RoundedOrbit.totalDyadicCells_goodMarks_le`、`RoundedOrbit.encodePair`、`RoundedOrbit.encodePair_prefixFree`、`RoundedOrbit.kraft_inequality`、`RoundedOrbit.entropy_le_prefixCode_length`、`RoundedOrbit.goodFamily_entropy_le` | 原資料のランダム二進格子の代わりに検証メモ §2.1 に従い、`FinitePacking.sum_card_dyadic_pairs_le` で良い印の二進セル総数を \(C_{\mathrm{cell}}(M\log(L+2)+\log(n+2))\) で評価。高さ \(H=\lceil\log_2(\max(1,n))\rceil\) の二進木符号 `encodeSet` と固定幅 \(\lceil\log_2(L+1)\rceil\) ビットのずれ符号を連結した自己区切り接頭語符号 `encodePair` が `(goodMarks, goodFamily)` を一意復元することを証明し、Kraft の不等式から \(H(V_{\mathrm{good}})\le C_{45}(\mathbb{E}M\log(L+2)+\log(n+2))\) (45) を導出。 |
| §13.3（(42)） | `Section13ExceptionBound.lean` | `RoundedOrbit.binaryKL`、`RoundedOrbit.envLawKL`、`RoundedOrbit.bernoulli_disjoint_exception_le`、`RoundedOrbit.neg_log_ref_sum_le_finiteKL`、`RoundedOrbit.expected_neg_log_ref_event_le_kl_add_entropy`、`RoundedOrbit.maxExceptionFamily_card_le`、`RoundedOrbit.expected_exceptionFamily_le` | 基準ベルヌーイ積分布 `bernoulliProductMass` 上の互いに素ブロック指数傾斜から大偏差評価 \(\le\exp(-D_{\mathrm{bin}}(d\Vert p_0)L|V|)\) を証明。有限 KL の台下界と条件付け不等式を (45) と結合し、\(M\le (C_M/L)(F+1)\) と \(\log(L+2)/L\le 4/\sqrt L\) を使って \(J\)、次に \(L_0\) を選ぶことで式 (42) を完成。 |

### 第13節の定数依存関係と第14節への接続

- **式 (39) (`truncSelfInfo_loss_le`)**: 外部定理 `External.SchlickeweiSubspaceTheorem` にのみ依存。\(\varepsilon>0\) に応じて \(K\) と \(B\) を選び、任意の \(n\) と任意の有限同時分布 \((I,p,x,\mathrm{env})\)（\(\mathrm{env}\) は非 IID 可、\(x\) は任意実数）に対して一様に成立。
- **式 (40) (`truncSelfInfo_window_le`)**: 外部定理不要。定数 \(C\) は \(a,b,A\) のみに依存し、\(C_K\) は \(a,b,A,K\) のみに依存（\(n,B\) や有限分布に非依存）。
- **式 (42) (`expected_exceptionFamily_le`)**: 外部定理不要（`A` も `exists_expansion_factor` により内部で構成）。
  - \(C_d = (D_{\mathrm{bin}}(d\Vert p_0))^{-1}\) は型レベルで \(K,B,\delta,\eta,L,n\) の外側に量化されており、\(p_0,d\) のみに依存（特に \(L\) に非依存）。
  - \(C_{\log}, L_0\) は \(a,b,p_0,d,K,B,\delta,\eta\) のみに依存し、\(L\ge L_0\)、任意の \(n\)、任意の有限同時分布 \((I,p,x,\mathrm{env})\) に一様。
- **第14節への接続性**:
  - `selfInfo` / `truncSelfInfo` は過去 \((\alpha, y_0, e_0, \dots, e_{i-1})\) のみで条件付けられており、環境 \(\mathrm{env}\) を含まない（検証メモ §3.1 準拠）。
  - すべての定理が任意の有限同時分布 \((I,p,x,\mathrm{env})\) に適用可能であり、第14節での条件付き分布や独立コピーへの適用にそのまま使える。
  - `alphaAvg` による可積分性 (`IntegrableOn ... alphaInterval volume`) もすべての期待値定理の結論に含めている。

## 第14節の証明の対応

| 箇所・式 | モジュール | Lean の主要定理 | 到達点・証明の構成 |
| --- | --- | --- | --- |
| 検証メモ §4.1–4.2（補題 (A), (B), (C)） | `Section14NormalWindow.lean` | `RoundedOrbit.normalWindowCost`、`RoundedOrbit.normalWindowCost_windowSum_le`、`RoundedOrbit.normalWindowCost_offsetAvg_le`、`RoundedOrbit.exists_windowLengths_avg_le`、`RoundedOrbit.rounded_orbit_entropy_le_of_normalWindowCost` | 通常窓の積分費用 \(P_m(w)=\log^+\sup_v \beta^m\int_{v-2}^{v+2}\exp(-F_w(x))\,dx\) の非負性・線形上界・1文字置換上界・(P′) 上界を証明。`WindowVariance.lean` の分散評価・望遠和を用いて補題 (A), (B), (C) を証明し、長さ・オフセットに依存しない補助語 \(U\) とのハミング距離 \(\le R_0\) により有限個の窓長 \(L_1,\dots,L_J\) の平均で通常窓費用を任意に小さく制御。幅1始点区間でのセルエントロピー上界（\(\log(M+2)\) なし）も証明。 |
| §14.3–14.4（(50)–(53)・三項分解） | `Section14Reduction.lean` | `RoundedOrbit.finiteKL_pushforward_le`、`RoundedOrbit.push_aggEnv_bernoulli`、`RoundedOrbit.floor_condEntropy_le_eq50`、`RoundedOrbit.klPenalizedEntropy_split_two`、`RoundedOrbit.klPenalizedEntropy_le_condEntropy_agg`、`RoundedOrbit.condEntropy_le_three_terms`、`RoundedOrbit.neg_log_subwindow_eq_sum_selfInfo` | 有限 KL のデータ処理不等式と単射選択子による基準ベルヌーイ測度の保存 \(K_v\pi^N=\pi^L\) を証明。式 (50), (51), (53) および三項分解（第1項 \(H(V\mid Y)\)、第2項通常窓 \(H(Y\mid W=w)\)、第3項例外窓の交差エントロピー）を形式化し、条件付き積分布の連鎖律により第3項の自己情報量が第13節の `selfInfo` の和に一致することを証明。 |
| §14.5（第1項・(54)） | `Section14TermOne.lean` | `RoundedOrbit.hammingCount_subwindowAggWord_le`、`RoundedOrbit.subwindow_term1_le`、`RoundedOrbit.offset_complete_term1_sum_le` | 窓長・オフセットに独立な補助語 `macroAuxWord` とのハミング距離 \(\le R_0\) を証明。第6.3節の式 (12) と検証メモ §1.2（シフト前固定の独立シフト平均）により第1項の上界 (54) を証明。 |
| §14.5（第2項・(55)–(56)） | `Section14TermTwo.lean` | `RoundedOrbit.abs_residual_decay_of_zero_errors`、`RoundedOrbit.subwindow_potential_superposition_le`、`RoundedOrbit.meanShifts_macroUseCand_interaction_le`、`RoundedOrbit.subwindow_term2_fiber_le`、`RoundedOrbit.macro_offsetAvg_term2_le` | 検証メモ §3.2 に従い \(H(Y\mid W=w)\le H(d\mid W=w)+H(Z\mid d,W=w)\) を幅1始点区間で評価。各座標の丸め差の指数重み符号化 (55)、二階微分上界による交差項・使用候補競合・非零誤差なし区間での等比減衰・右端 \(R_0\) 位置の費用 (56) を集計し、元の軌道費用係数を正確に 1 に保った大区間評価を証明。 |
| §14.6（第3項・(57)） | `Section14TermThree.lean` | `RoundedOrbit.meanShifts_distinct_pair_overlap_le`、`RoundedOrbit.bernoulli_single_block_exception_le`、`RoundedOrbit.macroMaxExceptionCard`、`RoundedOrbit.sum_macroMaxExceptionCard_le`、`RoundedOrbit.macro_offsetAvg_term3_le` | 式 (39) の切り詰め損失、他コピー使用候補の重なり評価（検証メモ §1.2 により \(1/L\) と相殺）、独立補充列の二項大偏差評価、および軽い／重い例外区間の分類を形式化。検証メモ §3.2 に従い大区間ごとの最大例外族濃度 `macroMaxExceptionCard` の劣加法性 `sum_macroMaxExceptionCard_le` を証明し、式 (42) を大区間ごとではなく全体で一度だけ適用できる形に接続。 |
| §14.3–14.6 統合（(52)・大区間平均） | `Section14Macro.lean` | `RoundedOrbit.klPenalizedEntropy_le_condEntropy_agg_subset_unnorm`、`RoundedOrbit.klPenalizedEntropy_split_blocks`、`RoundedOrbit.klPenalizedEntropy_shifted_split_offset`、`RoundedOrbit.macro_klPenalizedEntropy_le_of_windowLengths` | 非活性コピーへのダミー座標を排した部分集合 DPI、一般ブロック分割、シフト付きオフセット分割を証明。\(M=1+\lfloor \zeta m/(\bar k+1)\rfloor\) と \(\ell=\lfloor \tau m\rfloor\) を選び、有限個の窓長 \(L_1,\dots,L_J\) で平均して補題 (C) を適用し、単一大区間の完全上界を証明。 |
| §14 結論（(47)・`TwoPotentialClaim`） | `Section14Main.lean` | `RoundedOrbit.sum_orbitStepCondEntropy_le_distSqCost`、`RoundedOrbit.exists_boundaryCount_cover_alphaAvg_le`、`RoundedOrbit.global_twoPotential_fixed_params_le`、`RoundedOrbit.twoPotential_floor_condEntropy_le`、`twoPotentialClaim_of_subspace` | 二進位相平均（各 \(\alpha\) で \(u(\alpha)\) を選択し、明示的な可積分被覆 `g_bdry` と第13節 (42) の可積分関数で上界を作ってから \(\alpha\) 平均を一度だけ適用）により大区間評価を全体へ集計。検証メモ §4.3 の非循環パラメータ選択順で誤差係数 \(E_{\mathrm{err}}\le \sigma c_{\mathrm{quad}}\) を達成し、共通二次下界 \(K_n\le \mathbb{E}[F_\omega(x)]/c_{\mathrm{quad}}+1\) から式 (47) と `TwoPotentialClaim` を完成。 |

### 第14節の証明変更点・パラメータ依存関係・第15節への接続

- **原資料からの主な変更（検証メモ §1.1, §1.2, §3, §4 の反映）**:
  - 原資料 §14.1・§14.7 の定常極限・弱収束・各点エルゴード定理（式 (46), (48), (49)）は省略し、検証メモ §4 の有限和代替証明（補題 (A), (B), (C) と有限個の窓長 \(L_1,\dots,L_J\) の平均による望遠和相殺）で式 (47) を直接証明した。
  - 検証メモ §1.1 に従い、\(G_1\) 単独の (P) は仮定せず、組 \((G_0,G_1)\) の (P′)（`TwoPotentialGrowth`）のみを用いた。環境 \(\omega\) にも IID 仮定は置かず、任意の有限同時分布 \((I,\nu)\) と基準ベルヌーイ分布との相対エントロピー \(D_n\) を保持した。
  - 検証メモ §1.2 に従い、独立一様シフトを適用するすべての項で、元の列・残差・候補集合をシフト前に固定してからシフト平均を取った。
  - 検証メモ §3.2 に従い、第2項は幅1始点区間を用いて \(\log(M+2)\) を回避し、第3項では大区間ごとの最大例外族の和を全体の最大例外族で抑えた後に \(\alpha\) 平均を取り、第13節の式 (42) を全体で一度だけ適用して \(D_n\) の重複計上を防いだ。
- **パラメータの依存関係（検証メモ §4.3 の厳密な非循環順序）**:
  1. 目標予算 \(E_{\mathrm{target}}=\sigma c_{\mathrm{quad}}\)、\(\mathrm{bud}=E_{\mathrm{target}}/12\)。
  2. \(\tau\in(0,1/4)\) を \((\log_2(1+2\tau)+\tau)C_H\le \mathrm{bud}\) に選ぶ。
  3. \(\varepsilon>0\) を \(\varepsilon(1+C_{k0})\le \mathrm{bud}\) に選ぶ。
  4. 第13節式 (39) と第14節式 (54) から \(K,B,D_{\mathrm{cand}}\)（および \(C_{H^*}\)）を得る。
  5. \(R_0\ge 1\) を \(K_{\mathrm{lip}}\beta^{-R_0}C_{\mathrm{res}}C_{k0}\le \mathrm{bud}\) に選ぶ。
  6. \(\delta,\eta'>0\) を選び、第13節式 (42) から \((C_{\log},L_0)\) を得る（\(C_d\) は \(p_0,d_0\) のみに依存）。
  7. \(\nu\ge 4\) を十分大きく取り \(\zeta=\exp(-\nu/2)\) として境界・重なり・対相互作用・指数項をすべて \(\mathrm{bud}\) 以下に抑える。
  8. \(\rho>0\) と平均回数 \(J\ge 1\) を選び、\(\rho\) 項と \(C_*/J\) 項を各 \(\mathrm{bud}/3\) 以下にする。
  9. \(L_{\min}\ge\max(1,L_0)\) を選び、補題 (C) から \(L_1,\dots,L_J\ge L_{\min}\) と \(L_{\max}=\max_j L_j\) を得る。
  10. 最終定数 \(C_\sigma\) は上記定数のみから構成され、\(n\) や有限同時分布 \((I,\nu)\) には一切依存しない。
- **外部定理への依存**: `twoPotentialClaim_of_subspace` が受け取る外部定理は `External.SchlickeweiSubspaceTheorem` のみ（`ShmerkinSmallBallBound`・`ShmerkinUsukiStoppedPathBound`・`FiniteMeasureFourierCriterion` には依存しない）。
- **第15節への接続**: `twoPotentialClaim_of_subspace` は既存の `Targets.lean` の `TwoPotentialClaim`（`TwoPotentialEntropyEstimate`）を定義変更なしでそのまま証明しているため、第15.1節の Gibbs 傾斜分布に対する式 (47) の適用に直結できる。

## 第15節の証明の対応

| 箇所・式 | モジュール | Lean の主要定理 | 仮定・外部定理依存・証明の構成 |
| --- | --- | --- | --- |
| §15.1（(58)） | `Section15MomentBound.lean` | `twoPotentialBandIntegral`、`twoPotential_orbitCost_eventually_ge_mul_log`、`twoPotential_expected_bandIntegral_rpow_le`、`twoPotential_moment_summable` | 外部依存：`External.SchlickeweiSubspaceTheorem` のみ。共通二次下界から一様軌道費用下界 (10) を導き、セル Gibbs 分布と環境傾斜分布 \(\propto \pi^n(\omega)Z'_n(\omega)^s\) に式 (47)（\(\sigma=\gamma/2\)）を適用。\(s C_\sigma < 1\) を満たす \(n\) に独立な単一の \(s\in(0,1)\) を選び、KL 項を吸収して級数 \(\sum_{n\ge 1}\mathbb{E}_{\pi^n}[Z_n(\omega)^s]<\infty\) (58) を証明。 |
| §15.2（正規化・(31)・例外確率） | `Section15Normalize.lean` | `System.two_le_card_positiveScores_of_chi_lt_h`、`System.supportSystem`、`System.affineScores_h`、`System.affineScores_law`、`System.exists_normalized_system`、`System.renyiRate_bounds`、`System.tendsto_renyiEntropy_one`、`System.exceptionProb_tendsto_zero` | 外部依存なし。\(h>\chi\) の下では正確率得点が2個以上あることを示し、確率0の得点の除去・共通分母整数化・平行移動・最大公約数除算が \(h\) と絶対連続性を保存することを証明。検証メモ §5.1 に従い、Kingman の劣加法的エルゴード定理を用いず、式 (31)（`renyiRate_bounds`）と有限レニーエントロピーの \(q\to 1^+\) での微分連続性（`HasDerivAt`）および Markov 不等式から、任意の \(c_0<h\) に対し例外確率 \(p_k\to 0\) を直接証明。 |
| §15.2（(59)–(60)・`p=0` 分岐） | `Section15Blocks.lean` | `intDistPotential_potential`、`System.exists_section15_parameters`、`System.blockSystem_prefixSum_injective`、`System.blockSystem_chi_lt_h₂_of_exceptionProb_zero`、`System.condBlockMass_false_le`、`System.condBlockMass_diff_gcd_eq_one`、`System.exists_mask_param_eq60` | 外部依存なし。非循環なパラメータ順序（\(\kappa, \theta, d_0, g, N\)）で中央 \(N-2\) 桁の質量により通常・例外環境を定義し、独立な両端桁を利用して両環境の差分分布の最大公約数が 1 となること、`intDistPotential_potential` が `Potential` を満たすこと、および式 (59)・(60) を証明。検証メモ §1.3 に従い、\(p=0\) の場合は先に集約済みブロック和の単射性 `blockSystem_prefixSum_injective` を示してから \(Q_k=(Q_1)^k\) と \(h_2>\chi_{\mathrm{blk}}\) を導き、第8節の `collisionEntropySufficiency_of_external` へ接続。 |
| §15.3（(61)・`(P′)`） | `Section15Growth.lean` | `worstSpectrum_ge_of_stoppedPath`、`uniform_smallBall_of_stoppedPath`、`System.tBlockDiffPMF_le_eq61`、`System.tBlockDiff_uniformExponentialSeparation`、`System.twoPotentialGrowth_of_stoppedPath` | 外部依存：`External.ShmerkinUsukiStoppedPathBound` のみ。許容長さ \(T\) 語（例外率 \(\le\theta\)）の集約ブロック差分分布 \(\Delta_v^{(T)}\) について式 (61) と一様指数分離を証明。検証メモ §5.2 に従い、固定縮小率 \(R^T\)・有限メニューの全シフトに対する停止経路下界から非飽和の矛盾を導き、一様な小球評価を得る。語の逆順化による例外数保存・全 `false` 延長・結合・ガウス積分により `TwoPotentialGrowth` `(P′)` を証明。 |
| §15.4（(38a)・(62)） | `Section15Main.lean` | `System.absolutelyContinuous_of_blockSystem_ac`、`System.measurable_condBlockSeriesLaw`、`System.bind_condBlockSeriesLaw_eq`、`System.charFun_condBlockSeriesLaw_step`、`System.norm_charFun_condBlockSeriesLaw_sq_le`、`System.absolutelyContinuous_of_twoPotential_branch`、`shannonEntropySufficiency_of_external`、`entropyDensityEquivalence_of_external`、`absolutelyContinuous_iff_chi_lt_h_of_external`、`singular_iff_h_le_chi_of_external` | 外部依存：\(p>0\) 枝は `SchlickeweiSubspaceTheorem`・`ShmerkinUsukiStoppedPathBound`・`FiniteMeasureFourierCriterion` の 3 件、最終定理は `p=0` 枝（第8節）の `ShmerkinSmallBallBound` を加えた計 4 件。環境列 \(\omega\) 固定の条件付き測度 \(\mu_\omega\) の確率測度性・可測性・混合恒等式 \(\pi_\infty.\mathrm{bind}\,\mu_\omega=\mu_{\mathrm{blk}}\) を証明し、式 (58) と `ae_summable_of_expected_rpow` からほとんどすべての \(\omega\) での `MemLp (charFun μ_ω) 2 volume` と `HasSquareIntegrableDensity`（ゆえに \(\mu_\omega\ll\mathrm{volume}\)）を導く。`absolutelyContinuous_bind` で混合測度の絶対連続性（\(L^2\) 密度は主張しない）を得て、取り分けた \(g\) 桁との独立畳み込みおよびアフィン変換を戻して (38a) `ShannonEntropySufficiency` と (62) `EntropyDensityEquivalence` を完成。 |

### 第15節における原資料・検証メモからの設計判断

- **検証メモ §5.1 の採用**: §15.2 で Kingman の劣加法的エルゴード定理を形式化する代わりに、式 (31) と有限レニーエントロピーの \(q\to 1^+\) 連続性から必要な片側評価 `exceptionProb_tendsto_zero` を直接証明した。
- **検証メモ §1.3 の採用**: §15.2 の \(p=0\) の枝では、一段の最大点質量から直ちに \(h_2>\chi_{\mathrm{blk}}\) とせず、先に集約済みブロック値列の有限和単射性 `blockSystem_prefixSum_injective` を証明して \(Q_k=(Q_1)^k\) を導いたうえで第8節に接続した。
- **検証メモ §5.2 の採用**: §15.3 では斉次系用の `ShmerkinSmallBallBound` を非定常列へ適用せず、固定縮小率 \(R^T\)・有限許容メニューの全シフトに対して既存の `External.ShmerkinUsukiStoppedPathBound` を適用して一様小球評価と `(P′)` を証明した。
- **未証明箇所**: 主目標（`CollisionEntropySufficiency`・`SinglePotentialClaim`・`TwoPotentialClaim`・`ShannonEntropySufficiency`・`EntropyDensityEquivalence`）に関する未証明箇所（`sorry` や未証明の中間仮定）は残っていない。既存の4件の外部引用定理のみを明示的引数として保持している。

## 整数底（\(r=1/b\)）および全有理縮小率統合の証明の対応

既存の `System`（`1 < a < b`）および第3・5–8・13–15節の定義・証明は一切変更せず、整数底モデル `IntegerBaseSystem` と全有理縮小率モデル `RationalSystem` を追加して証明した（有限判定アルゴリズムの形式化は対象外）。

| 箇所 | モジュール | Lean の主要定理 | 外部定理依存・証明の構成 |
| --- | --- | --- | --- |
| \(L^\infty\) 密度と階層・モデル・\(h\le\chi\)・純型性 | `IntegerBaseModel.lean` | `HasEssentiallyBoundedDensity`、`hasEssentiallyBoundedDensity_of_le_smul_volume`、`HasEssentiallyBoundedDensity.hasSquareIntegrableDensity`、`hasEssentiallyBoundedDensity_of_map_mul`、`IntegerBaseSystem.tendsto_prefixEntropy_div`、`IntegerBaseSystem.h_le_chi`、`IntegerBaseSystem.law_pure_type` | **外部依存なし**。Radon–Nikodym 導関数の一様上界から `L^∞` 密度を構成し、確率測度では \(\int f^2\le M\int f=M\) により Fourier 判定定理なしで `HasSquareIntegrableDensity` へ接続。共通分母整数化と有界区間から \(|\operatorname{supp}(S_n)|\le C b^n\) を示し \(h\le\chi=\log b\) を証明。自己相似分解と特性関数の一意性から純型性を証明。 |
| 小数部分の不変性と分割エントロピー率 | `IntegerBaseFractional.lean` | `FiniteRVEntropy.entropy_prod_le`、`FiniteRVEntropy.abs_entropy_add_sub_le`、`IntegerBaseSystem.map_Tb_fractLaw`、`IntegerBaseSystem.partEntropy_subadditive`、`IntegerBaseSystem.exists_abs_partEntropy_sub_prefixEntropy_le`、`IntegerBaseSystem.tendsto_partEntropy_div`、`IntegerBaseSystem.h_eq_sInf_partEntropy_div` | **外部依存なし**。\(Y=(c/b)X\) の小数部分 \(Z=\{Y\}\) が \(T_b(z)=\{bz\}\) の下で分布不変であることを証明。分割エントロピー \(E_n=H(\lfloor b^n Z\rfloor)\) に対し \(0\le E_n\le n\log b\) と（独立性を仮定しない）劣加法性 \(E_{n+m}\le E_n+E_m\) を証明。\(b^n Y = U_n + Y_{\mathrm{tail},n} = b^n\lfloor Y\rfloor + K_n + \dots\) の有限整数摂動評価から \(|E_n-H_n|\le C_0\) と \(h=\lim E_n/n=\inf_{n\ge 1}E_n/n\) を導出。 |
| 整数底の完全特徴付け・\(r=1/2\) 具体例 | `IntegerBaseEquivalence.lean` | `eq_inv_card_of_sum_negMulLog_eq_log_card`、`IntegerBaseSystem.fractLaw_eq_volume_restrict_Ico_of_h_eq_chi`、`IntegerBaseSystem.hasEssentiallyBoundedDensity_of_h_eq_chi`、`IntegerBaseSystem.h_eq_chi_of_absolutelyContinuous`、`IntegerBaseSystem.absolutelyContinuous_iff_h_eq_chi`、`IntegerBaseSystem.hasDensity_iff_h_eq_chi`、`IntegerBaseSystem.hasSquareIntegrableDensity_iff_h_eq_chi`、`IntegerBaseSystem.hasEssentiallyBoundedDensity_iff_h_eq_chi`、`IntegerBaseSystem.singular_iff_h_lt_chi`、`fairBernoulliHalf_h_eq_chi`、`bernoulli_half_hasEssentiallyBoundedDensity` | **外部依存なし**。\(h=\chi\) から全 \(n\) で \(E_n=n\log b\)・一様性・`Measure.ext_of_Iic` による \(Z\sim\mathrm{Unif}[0,1)\)・\(\mathrm{Law}(Y)\le\mathrm{volume}\)・\(L^\infty\) 密度を導出。逆方向は \(Z\ll\mathrm{volume}\) の密度切り詰め \(\{f_Z\le M\}\) と `Real.concaveOn_negMulLog` により任意の \(\varepsilon\in(0,1)\) で \(h\ge(1-\varepsilon)\chi\) を示して \(h=\chi\) を得る。純型性と合わせて \(\mu\perp\mathrm{volume}\iff h<\chi\) を証明し、公平な \(r=1/2\) ベルヌーイ畳み込みで \(h=\chi\) と \(L^\infty\) 密度を確認。 |
| 全有理縮小率モデルと統合定理 | `RationalSystem.lean` | `RationalSystem`、`RationalSystem.toIntegerBase_law` / `_h` / `_chi` / `_hasDensity`、`RationalSystem.toSystem_law` / `_h` / `_chi` / `_hasDensity`、`rational_absolutelyContinuous_iff`、`rational_hasDensity_iff`、`rational_singular_iff` | 外部依存：既存の4件（`SchlickeweiSubspaceTheorem`・`ShmerkinSmallBallBound`・`ShmerkinUsukiStoppedPathBound`・`FiniteMeasureFourierCriterion`、いずれも非整数底 `1 < a` の枝でのみ使用）。`a = 1` と `IntegerBaseSystem`、`1 < a` と既存 `System` の間で測度・\(h\)・\(\chi\)・密度の一致を証明した上で、全既約有理縮小率 \(0<a<b,\ \gcd(a,b)=1\) に対する絶対連続性と特異性の統合特徴付けを証明（非整数底について一般の \(L^2/L^\infty\) 密度は主張しない）。 |

## 検証メモの反映

- §13.2–13.3 では検証メモ §2.1–2.2 を全面反映した。
  - 予測分布 `futurePred` は過去と \(\alpha\) のみの関数とし、丸め境界数 `boundaryNearCount` は符号長の上界評価にのみ使用。`headCand` は有理点証人で定義して \(\alpha\) に関する可測性を確保した。
  - 式 (43) では群サイズと近傍数の和ではなく \(\max(|G(c)|, m_c(s))\) を用い、\(C_*=2C\) で対数項を吸収した。
  - 式 (44) では良い印の抽出後も、空スケールと近傍数は除外前の印集合 \(P\) で評価した。
  - 式 (45) ではランダム二進格子を使わず、検証メモ §2.1 の `FinitePacking.sum_card_dyadic_pairs_le` により決定的二進木セル数を抑え、印とずれの組 `(goodMarks, goodFamily)` に対する具体的な接頭語符号 `encodePair` と Kraft の不等式で \(H(V_{\mathrm{good}})\) を直接評価した。

- §7.1 のシフト平均では、元の始点と候補集合をシフト前に固定した。§7.2 では二進区間の左端を距離の天井で定め、位相の平均から尾部費用を小さくする位相を正の余裕付きで選ぶ。各位置の尾部確率の上界は原資料の値を保つ。ゼロ質量の過去には重みゼロを割り当てる。

- §14 冒頭の「第5節の仮定」には個別の (P) を含めると強すぎる。検証メモ §1.1 に従い、両ポテンシャルには非負性、周期性、`C²`、原点でゼロ、二次下界を要求し、組に (P′) を要求する。二つの二次下界の定数の小さい方が共通定数になる。`TwoPotentialClaim` は `0 < p < d₀/8` の枝。
- §14.5 のシフト平均にはシフト前に列が固定される仮定が要る。検証メモ §1.2 の二列の有限和を `shift_average_le` にした。
- §15.2 の `p=0` の枝に一段の最大質量だけを使うと、ブロック間の重複を見落とす。集約済み値列の単射性と指数分離を先に使い、衝突確率の冪の等式 \(Q_k=(Q_1)^k\) を接続した（`Section15Blocks.lean` の `System.blockSystem_prefixSum_injective`・`System.blockSystem_chi_lt_h₂_of_exceptionProb_zero` で実装済み）。
- §6 では検証メモ §2.1 の充填数法を使う。尺度を直接 \(R^{j+1}\) とし、充填半径を \(R^j\) と \(R^{j+2}\) に取ることで差の和を望遠和にする。監査メモどおりの二進尺度と半開区間の仮定でも、`FinitePacking.sum_card_dyadic_pairs_le` が多重度を含めた総数を抑える。§13.3 にも再利用できる。§14 の極限部分には検証メモ §4 の有限和の代替証明を選んだ。分散評価と相殺を形式化済み。

## 外部定理の依存

方針B Phase 2 の `schlickeweiSubspaceTheorem_of_source` は、Evertse 講義録（May 2011）Theorem 1.1 の有理係数・形式数と変数数が等しい場合を入力に取る。一般位置は一次独立性に一致し、有理係数行列の非零行列式は局所体への埋め込みで非零のまま。原始性、最大座標ノルム、各素点の積は既存の定義と一致し、空の有限素点集合では有限素点側の積が 1 になる。各真部分空間の双対零化部分空間から非零形式を選ぶ接続を Lean で証明した。

方針B Phase 1 の `finiteMeasureFourierCriterion` は外部引数なしで証明済み。周波数変換した特性関数と $L^2$ 逆変換をシュワルツ試験関数で結び付ける。有限測度とルベーグ測度を支配する和測度の上で Radon–Nikodym 密度を比較し、逆変換の実部の正部分を `withDensity` の密度として得る。

方針B Phase 3 の `External.shmerkinSmallBallBound_of_source` は Shmerkin v3 の Definition 6.1 と Theorem 6.2 の開球評価を既存の閉区間評価に接続する。多項式の係数に使う差は正質量の台から取り、有限 PMF の零質量の得点は法則と最大原子質量に寄与しない。語長 $N$ の分離を次数 $N-1$ の多項式に移す。指数に余裕を設け、半径を倍にした開球の評価から閉区間の定数 1 を得る。衝突エントロピー十分性と公平な有理ベルヌーイ畳み込みの密度・絶対連続性には原典版2入力の定理を追加済み。

方針B Phase 4 では、固定縮小率の Markov 軌道核と有限メニューの全シフト遷移を構成済み。状態空間のコンパクト距離化可能性と Borel 構造、有限分岐、軌道和の可測性、厳密な停止条件と床プラス1の式、無限軌道の有限周辺法則を証明した。`FixedRatioMarkovModel.prefixKernel_singleton` は接頭辞の単点質量を遷移確率の積で表し、`FullShiftMarkov.prefixKernel_path_probability` は全シフトの場合の積公式を与える。`FullShiftMarkov.prefixKernel_eq_independent` は、独立な得点列を状態列に写した分布と Markov 接頭辞分布が各有限時刻で一致することを示す。

`FullShiftMarkov.orbitKernel_eq_independent` は有限周辺分布からの一意性で無限軌道分布を同定する。従来のタイムアウトは、軌道測度の有限射影を直接射影族に採用して解消した。`FullShiftMarkov.lawKernel_eq_seriesLaw` は初期得点を含む軌道の符号化測度を、独立級数の法則のアフィン像として同定する。`FullShiftMarkov.stoppedEnergy_eq` は経路を得点和で集約せずに停止エネルギーを既存の語のエネルギーに一致させる。`FullShiftMarkov.endpoints_subset` は端点対が最終得点の有限集合で添字付けされることを示す。

Phase 5 の分離の移行は `FullShiftMarkov.stoppedSupport_separation` で証明済み。語長 `N` から `m = ⌊N log₂(1/r)/2⌋₊` を選び、同じ正確率の尾部で延長した語の分離を停止尺度に移す。分離指数を大きく取り、初期得点に続く倍率 `r` を吸収した。`DyadicAffineEnergy.affine_comparison` は二つの半開区間分割の交差セルに対して有限和の冪不等式を適用し、両方向の二進エネルギーを倍率のみに依存する定数で比較する。この評価を全状態での上限に移し、対数と尺度で正規化した後の差が \(O(1/m)\) となることから最悪スペクトルを一致させた。停止経路については正値性と上界 1 を証明し、状態上の指数の下限とエネルギーの上限をとる既存定義を照合した。

`External.ShmerkinUsukiSource` は原典 v1 の Lemma 4.4 のスペクトル極限と、Corollary 5.5・Theorem 6.1 の組合せを、1次元・固定縮小率・コンパクト距離化可能な状態空間・有限分岐に特化して記述する。Definition 5.1 の各整数尺度での一様有限性と劣指数的端点成長、Definition 6.4 の分割条件を明示した。全シフトでは端点対の個数は得点数以下で、分離には全支持を1クラスとする。符号化は初期得点を含み、停止条件は狭義。台について原典 §2.3 が認める一様有界版を採用し、`FixedRatioMarkovModel.exists_bound_orbitCode` で幾何級数による一様上界を証明した。

`FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source` が原典版を既存の有限メニュー評価に接続する。Phase 1–5 の結果を `SourceTheorems.lean` に統合済み。非整数底の Shannon 十分性・密度との同値性と、有理底全体の絶対連続性・密度・特異性の特徴付けの原典版入力は `SchlickeweiSource`、`ShmerkinTheorem62`、`ShmerkinUsukiSource` の3件。原典の定理そのものは外部入力であり、Lean で証明した範囲はその特殊化と既存の主定理への接続。

Mathlib は `StableMatching` と同じコミット `0df444a360eaa60ab8c11dca51a86af692955474`。Radon–Nikodym、独立積測度、Fekete の補題、Cayley–Hamilton、有理根定理を使用した。

[ExternalResults.lean](RationalSelfSimilarMeasures/ExternalResults.lean) には、Mathlib のソース検索で該当する宣言を確認できなかった引用結果を、明示的な引数として受け取れる命題の形で置いた。次元定理と部分空間定理は原資料で使う設定に特化した。検証済みの証明の依存先は、上記の Mathlib の結果とリポジトリ内で証明した補題。

- §6.1 と (10) が明示的に受け取る。有理係数で変数と形式が同数の場合。原始化に使う最大公約数はモノミアル座標を割るため、選んだ素点のみで積公式が成り立つ。 [Schlickewei の部分空間定理（Evertse 講義録 Theorem 1.1）](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
- §8.1 の斉次・指数分離の次数 (q) の次元公式と小球評価。 [Shmerkin Theorem 6.2](https://arxiv.org/pdf/1609.07802#page=47)
  - 小球評価は引用元では開球で書かれている。より大きい指数を許容範囲内で選び、半径 \(h\) の閉球を半径 \(2h\) の開球で覆って吸収すると、Lean の閉区間の形が得られる。
- §15.3 の固定縮小率・有限個のマスクの全シフトに対する停止経路下界。引用論文の一般のモデルからこの設定への適用手順は検証メモ §5.2 に対応する。 [Shmerkin–Usuki Corollary 5.5、Theorem 6.1](https://arxiv.org/html/2611.00962v1)
- §8.3 と §15.4 の有限測度の特性関数が (L^2) ならその測度は (L^2) 密度を持つという Plancherel の帰結。Mathlib の (L^2) Fourier 変換は既存で、有限測度へのこの帰結を別の命題として記述した。§8.3 の Lean 証明はこの命題を明示的に受け取る。

## 再検証

`lean_miscellaneous_1` 内の `/root/rust-repo/RationalSelfSimilarMeasures` で次を実行する。Lean は `4.33.1`。ローカルでは指定コンテナ内の `StableMatching` の Mathlib キャッシュを再利用した。

```sh
lake build
lake env lean MainStatements.lean
lake env lean VerifyAxioms.lean
```

`VerifyAxioms.lean` は証明済みの段階ごとの主要定理に対し `#print axioms` を実行する。第7節の最終定理 `singlePotentialClaim_of_subspace`、第8.3節の `collisionEntropySufficiency_of_external`、第8.4節の `bernoulliConvolution_hasSquareIntegrableDensity_of_rat`、`bernoulli_two_thirds_L2`、`bernoulli_two_thirds_absolutelyContinuous`、第13節の主要定理 `RoundedOrbit.truncSelfInfo_loss_le`（(39)）、`RoundedOrbit.truncSelfInfo_window_le`（(40)）、`RoundedOrbit.expected_empty_scale_harmonic_le`（(43)）、`RoundedOrbit.goodMark_neighborCount_ge`（(44)）、`RoundedOrbit.goodFamily_entropy_le`（(45)）、`RoundedOrbit.expected_exceptionFamily_le`（(42)）、第14節の主要定理 `RoundedOrbit.exists_windowLengths_avg_le`（補題 (C)）、`RoundedOrbit.twoPotential_floor_condEntropy_le`（(47)）、`twoPotentialClaim_of_subspace`（`TwoPotentialClaim`）、第15節の主要定理 `twoPotential_moment_summable`（(58)）、`System.condBlockMass_false_le`（(59)）、`System.exists_mask_param_eq60`（(60)）、`System.tBlockDiffPMF_le_eq61`（(61)）、`System.twoPotentialGrowth_of_stoppedPath`（`(P′)`）、`shannonEntropySufficiency_of_external`（(38a)）、`entropyDensityEquivalence_of_external`（(62)）、`absolutelyContinuous_iff_chi_lt_h_of_external`、`singular_iff_h_le_chi_of_external`、および整数底・全有理縮小率の主要定理 `IntegerBaseSystem.h_le_chi`、`IntegerBaseSystem.tendsto_partEntropy_div`、`IntegerBaseSystem.absolutelyContinuous_iff_h_eq_chi`、`IntegerBaseSystem.hasSquareIntegrableDensity_iff_h_eq_chi`、`IntegerBaseSystem.hasEssentiallyBoundedDensity_iff_h_eq_chi`、`IntegerBaseSystem.singular_iff_h_lt_chi`、`bernoulli_half_hasEssentiallyBoundedDensity`、`rational_absolutelyContinuous_iff`、`rational_singular_iff` の出力はいずれも Lean 標準の `propext`、`Classical.choice`、`Quot.sound` のみ。外部引用定理は公理として登録せず、必要な定理の明示的な引数にした（整数底の定理群は外部引用定理を一切必要としない）。
