# 有理底の自己相似測度のエントロピーと密度

[English](PROOF.md) · [Lean の定理文](MainStatements.lean)

## 設定と結論

互いに素な正整数 $a,b$ に対し $r=a/b\in(0,1)$ とする。$D_0,D_1,\ldots$ を有限個の有理得点上の同一分布に従う独立な確率変数とし、$X=\sum_{j\ge0}r^jD_j$、$\mu=\operatorname{Law}(X)$、$S_n=\sum_{j<n}r^jD_j$ と置く。$p_n(s)=\mathbb P(S_n=s)$ に対して次を定める。

$$
H_n=-\sum_s p_n(s)\log p_n(s),\qquad
Q_n=\sum_s p_n(s)^2,\qquad
h=\lim_{n\to\infty}H_n/n,\quad
h_2=\lim_{n\to\infty}(-\log Q_n)/n,\quad
\chi=\log(b/a).
$$

対数は自然対数とする。和は相異なる有限部分和の値について取り、同じ値を与える語の質量を先に集約する。零質量の項の寄与はゼロとする。独立性と集約により両エントロピー列は劣加法的であり、各率は存在して $n\ge1$ にわたる下限に等しい。[Entropy.lean](RationalSelfSimilarMeasures/Entropy.lean) · [IntegerBaseModel.lean](RationalSelfSimilarMeasures/IntegerBaseModel.lean)

| 縮小率 | ルベーグ確率密度が存在する条件 | 特異となる条件 | 密度に関する追加の結論 |
|---|---|---|---|
| $a=1$ | $h=\chi$ | $h<\chi$ | 等号なら密度は $L^\infty$ と $L^2$ に属する。 |
| $a>1$ | $h>\chi$ | $h\le\chi$ | $h_2>\chi$ なら密度は $L^2$ に属する。 |

非整数底の $L^2$ の主張は十分条件である。Shannon エントロピーによる同値性が特徴付けるのは $L^1$ 確率密度の存在である。

整数底の結論と、非整数底で厳密不等号が必要であることは Lean と Mathlib から証明する。非整数底の Shannon エントロピーによる十分条件には後述する3件の外部定理を使い、衝突エントロピーによる $L^2$ 十分条件には Schlickewei と Shmerkin の2件を使う。公平な二得点 $0,1$ と有理数 $1/2<r<1$ の場合、有理根定理により異なる語の有限部分和は相異なる。したがって $Q_n=2^{-n}$、$h_2=\log 2>\chi$ となり、$r=2/3$ を含む各測度はこの2件の外部定理の下で $L^2$ 密度を持つ。[BernoulliConvolution.lean](RationalSelfSimilarMeasures/BernoulliConvolution.lean) · [SourceTheorems.lean](RationalSelfSimilarMeasures/SourceTheorems.lean)

Lean の `S.HasDensity` は `S.law` を表す非負のルベーグ確率密度の存在を表す。$L^2$ 密度には指数2の `MemLp` をさらに要求する。主要な宣言は `rational_hasDensity_iff_of_sources`、`rational_absolutelyContinuous_iff_of_sources`、`rational_singular_iff_of_sources`、`entropyDensityEquivalence_of_sources`、`collisionEntropySufficiency_of_sources` である。[MainStatements.lean](MainStatements.lean) · [VerifyAxioms.lean](VerifyAxioms.lean)

## 非整数底で厳密不等号が必要な理由

独立な尾部 $X'$ が $\mu$ に従うとき、$X$ は $S_n+r^nX'$ と分布が一致する。絶対連続性の下で、$S_n$ を固定したときの $X$ のアフィン変換された密度から $I(S_n;X)=n\chi$ を得る。密度比の対数を切り詰める積分の議論により、この等式を扱える。従って $n\chi\le H_n$ である。得点の分母を払った後、$b^{n-1}S_n$ の $a^n$ を法とする剰余類は、十分長い有限部分和から復元できる。剰余類のエントロピーの評価と組み合わせると、$h=\chi$ の場合、$X$ を与えたときの剰余類の条件付きエントロピーはゼロになる。[PrefixDensity.lean](RationalSelfSimilarMeasures/PrefixDensity.lean) · [ResidueEntropy.lean](RationalSelfSimilarMeasures/ResidueEntropy.lean)

同じ剰余類の相異なる部分和は格子上で分離する。異なる剰余類の値も、固定した $\eta>0$ に対して $\eta r^n$ より近づけない。密度が正の集合は十分小さな平行移動と正測度で重なるため、近すぎると正測度の集合上で二つの剰余類に正の条件付き確率が生じるからである。分離とエントロピーの下界から $(b/a)^n\le|\operatorname{supp}S_n|\le C(b/a)^n$ を得る。語の等値性を判定する有限オートマトンで台を数えると整数行列が得られ、この両側評価と行列の漸化式から $b/a$ がモニックな特性多項式の根になる。有理数である代数的整数は整数なので、$a>1$ に矛盾する。等号の場合の特異性は純型性から従う。[Necessary.lean](RationalSelfSimilarMeasures/Necessary.lean) · [WordCount.lean](RationalSelfSimilarMeasures/WordCount.lean) · [Recurrence.lean](RationalSelfSimilarMeasures/Recurrence.lean) · [PureType.lean](RationalSelfSimilarMeasures/PureType.lean)

## Fourier 解析による $L^2$ 密度の十分条件

1. 得点分布の特性関数の絶対値の二乗に小さな正の定数分を混ぜ、負の対数を取って周期的な非負ポテンシャル $G$ を得る。正規化後の周波数では $G$ を整数格子への距離の二乗で下から抑えられる。$h_2>\chi$ から、最大原子質量が収縮率より小さい指数分離済みのブロック系を選ぶ。間引いたブロック法則に Shmerkin の小球評価を適用し、ガウス関数の Fourier 変換を使って、区間中心に一様な積分成長評価 (P) を得る。[PositiveMask.lean](RationalSelfSimilarMeasures/PositiveMask.lean) · [ThinnedBlock.lean](RationalSelfSimilarMeasures/ThinnedBlock.lean) · [Section8Growth.lean](RationalSelfSimilarMeasures/Section8Growth.lean)
2. 周波数を拡大して得る丸め整数軌道では、比例区間内の非零誤差数が、許容される始点と丸めパラメータについて一様に発散する。疎な誤差を結ぶ恒等式と部分空間定理を使い、離れた指数から固定の線形関係が生じる可能性を排除する。決定論的な充填数で候補幅の大きい位置の寄与を評価し、予測分布の交差エントロピーでそこでの条件付きエントロピーを抑える。[OrbitSubspace.lean](RationalSelfSimilarMeasures/OrbitSubspace.lean) · [OrbitUniformGrowth.lean](RationalSelfSimilarMeasures/OrbitUniformGrowth.lean) · [OrbitPacking.lean](RationalSelfSimilarMeasures/OrbitPacking.lean) · [OrbitEntropyLocalization.lean](RationalSelfSimilarMeasures/OrbitEntropyLocalization.lean)
3. 独立な丸め軌道を時間シフトして重ねる。候補集合を固定してからシフトを平均し、重複の費用を抑えて得た局所エントロピー評価を全区間に広げる。セルの代表点にポテンシャルの指数重みを付けた分布を選び、エントロピー評価を積分上界に移す。一様な非零誤差数で多項式損失を吸収して総和可能性 (S) を得る。正のマスクから元の Fourier 積に戻して $\widehat\mu\in L^2$ を示し、有限測度の Fourier 判定で密度を得る。[OrbitLocalEntropy.lean](RationalSelfSimilarMeasures/OrbitLocalEntropy.lean) · [OrbitGlobalEntropy.lean](RationalSelfSimilarMeasures/OrbitGlobalEntropy.lean) · [PotentialSummation.lean](RationalSelfSimilarMeasures/PotentialSummation.lean) · [CollisionSufficiency.lean](RationalSelfSimilarMeasures/CollisionSufficiency.lean)

## Shannon エントロピーによる十分条件

有理得点を正規化し、独立で指数分離するブロックを選ぶ。ブロック値の質量がとくに大きい事象を例外として分ける。例外確率がゼロなら、ブロックの最大原子質量が衝突確率を抑えるため、ブロック法則に衝突エントロピーによる十分条件を適用できる。

例外確率が正なら、ブロック型の列で条件付け、通常型と例外型のブロック法則から二つの正の Fourier マスクを作る。許容される環境ブロックは得点分布の有限メニューを与える。最大原子質量の評価、一様指数分離、Shmerkin–Usuki の停止経路不等式から、$q>1$ に対する最悪 $L^q$ スペクトルが $q-1$ 以上であることを示す。これにより1未満の任意の正の指数で一様な小球評価が得られ、条件付き積の成長条件 (P′) が従う。

二種類のポテンシャルに対するエントロピー評価では、未来の誤差から過去の誤差を予測し、群にまとめた例外位置を数えて例外ブロックの情報量を抑える。局所的なシフト評価と全区間のエントロピー上界で、条件付き Fourier 積分の小さな正のべきの平均を有限にする。その結果、ほとんどすべての条件付き法則が $L^2$ 密度を持ち、それらを混合した元の法則は絶対連続となる。[Section13ExceptionBound.lean](RationalSelfSimilarMeasures/Section13ExceptionBound.lean) · [Section14Main.lean](RationalSelfSimilarMeasures/Section14Main.lean) · [Section15Growth.lean](RationalSelfSimilarMeasures/Section15Growth.lean) · [Section15Main.lean](RationalSelfSimilarMeasures/Section15Main.lean)

## 整数底の場合

$r=1/b$ なら、$X$ を定数倍したものの小数部分は、$b$ 倍して小数部分を取る写像の下で分布不変である。深さ $n$ の $b$ 進分割のエントロピーは $H_n$ との差が一様有界であり、$n\log b$ 以下である。$h=\log b$ なら劣加法性により各深さで等号となり、すべてのセルの確率が等しい。この性質から小数部分が $[0,1)$ 上の一様分布であることが従い、元の実数直線上の測度はルベーグ測度の定数倍に支配される。逆に絶対連続なら、小数部分の密度が一定値以下に収まる集合に、確率1に任意に近い質量を確保できる。その集合上で分割エントロピーを評価して $h=\log b$ を得る。$h<\log b$ の場合は純型性により特異になる。[IntegerBaseFractional.lean](RationalSelfSimilarMeasures/IntegerBaseFractional.lean) · [IntegerBaseEquivalence.lean](RationalSelfSimilarMeasures/IntegerBaseEquivalence.lean)

## 外部定理の原典と Lean で証明した接続

- **`External.SchlickeweiSource`。** Evertse の2011年5月の講義録 Theorem 1.1（Schlickewei, 1977）。有理係数で形式数と変数数が等しく、有限個の素数を取る場合に特殊化する。一般位置の条件は一次独立性となり、高さは座標の絶対値の最大値である。原始整数ベクトルを有限個の真部分空間で覆う結論を使い、各真部分空間上で消える非零有理線形形式を選ぶところを Lean で証明する。[Evertse, *The p-adic Subspace Theorem*](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf) · [SchlickeweiSource.lean](RationalSelfSimilarMeasures/SchlickeweiSource.lean)
- **`External.ShmerkinTheorem62`。** Shmerkin、arXiv:1609.07802v3、Definition 6.1 と Theorem 6.2 の小球評価。固定縮小率と有限有理得点の分布に特殊化し、正質量の台による多項式の指数分離、実際の最大原子質量、開球を用いる。Lean は語の指数分離を多項式の指数分離に移し、最大原子質量の任意の上界を使えることを示す。指数に余裕を取り、半径の上限を小さくして閉区間の評価に変換する。[Shmerkin, *On Furstenberg’s intersection conjecture, self-similar measures, and the $L^q$ norms of convolutions*](https://arxiv.org/pdf/1609.07802v3#page=47) · [ShmerkinSource.lean](RationalSelfSimilarMeasures/ShmerkinSource.lean)
- **`External.ShmerkinUsukiSource`。** Shmerkin–Usuki、arXiv:2611.00962v1。最悪スペクトルの極限の存在には Lemma 4.4、平坦化には Corollary 5.5、停止経路の下界には Theorem 6.1 を使う。1次元、固定縮小率、コンパクト距離化可能な状態空間、有限分岐に特殊化する。$T(q)<q-1$ は直線上の非飽和性の1次元での形である。端点数の劣指数成長と分割内の一様指数分離は Definitions 5.1 と 6.4 に対応し、台の一様有界性は §2.3 による。Lean は全シフトの Markov 核を構成し、時刻0の初期得点を含む法則を独立級数のアフィン像と同定する。厳密な停止時刻は $\lfloor m\log 2/\log(1/r)\rfloor+1$ である。アフィン変換下でスペクトルを照合し、停止路の質量を語の質量に一致させ、端点数を得点数で抑え、語長での分離を1クラスの停止経路の分離へ移すところも Lean で証明する。[Shmerkin–Usuki, *Markov-driven self-similar measures and non-homogeneous slicing*](https://arxiv.org/html/2611.00962v1) · [ShmerkinUsukiSource.lean](RationalSelfSimilarMeasures/ShmerkinUsukiSource.lean)

ここで $\mathcal D_m$ を半開二進区間の分割、$E_m(\nu)=\sum_{I\in\mathcal D_m}\nu(I)^q$、$P_x^{[m]}$ を状態 $x$ からの停止経路の法則とする。原典版のスペクトルと非飽和時の不等式は、底2の対数で次の形になる。

$$
T(q)=\lim_{m\to\infty}\frac{-\log_2\sup_x E_m(\mu_x)}{m},
\qquad
\liminf_{m\to\infty}\inf_x
  \frac{-\log_2 \sum_z P_x^{[m]}(\{z\})^q}{m}\le T(q).
$$

左辺の和は停止経路について取る。全シフトでは各正質量の経路が一つの正質量の語に対応し、その確率は得点確率の積になる。また、アフィン変換の前後で二進エネルギーを両方向に比較すると、対数の差は状態と尺度に一様に有界になる。この二つの事実を使って、原典版の不等式に現れる量を、Lean で使う有限メニューの量に同定する。[DyadicAffineEnergy.lean](RationalSelfSimilarMeasures/DyadicAffineEnergy.lean) · [FixedRatioMarkov.lean](RationalSelfSimilarMeasures/FixedRatioMarkov.lean)

上記3件は明示的な命題の引数であり、それらの原典の証明は外部にある。各原典版からこの証明で用いる形への接続は Lean の定理である。有限測度の Fourier 判定 `finiteMeasureFourierCriterion` は Mathlib の Plancherel 等長性と Fourier 反転公式から Lean で証明する。$L^2$ 逆変換が滑らかな試験関数上で元の測度を表すことを示し、測度の一意性と正値性から非負の密度を得る。[FiniteMeasureFourier.lean](RationalSelfSimilarMeasures/FiniteMeasureFourier.lean)
