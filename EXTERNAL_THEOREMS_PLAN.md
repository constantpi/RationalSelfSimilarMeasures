# 外部定理の整理・追加形式化計画（方針B）

## 1. 目的と対象範囲

現在の非整数有理底の主定理は、4件の外部命題を明示的な引数として受け取る形で形式化されている。それらは引用文献の結果を本研究の用途に特化したものである。本計画では、原典と直接比較しやすい命題を外部入力として採用し、そこから現在の外部命題を導く数学的な接続をLeanで検証する。Fourier判定については、Mathlibの既存の解析学の結果を用いて外部入力自体を解消する。

- 本文の基準コミットは [30251b6](https://github.com/constantpi/RationalSelfSimilarMeasures/commit/30251b6fd6bc228fddfd2b691912dc2d3035f58f)。Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`（[lake-manifest.json](lake-manifest.json)）。
- 現状の外部命題は [ExternalResults.lean](RationalSelfSimilarMeasures/ExternalResults.lean)、主定理の型は [MainStatements.lean](MainStatements.lean)、証明の対応状況は [PROGRESS.md](PROGRESS.md) に記録されている。
- 最近のAIによる原典照合では、4件とも既存結果から導けるという自然言語の議論を得た。ただし、以下の接続はまだLeanで証明されていない。人間による原典の確認・専門家の査読を実施済みとするものでもない。
- 原典の証明そのものの形式化や、今回用いない高次元・代数的係数などの全一般性の実装は対象外。引用元に照らして明示的に正当化できる特殊化を許容する。
- 既存の `System`、`IntegerBaseSystem`、`RationalSystem`、エントロピー率、密度の定義、証明済みの定理を維持する。有限判定アルゴリズムの形式化も本計画の対象外。

## 2. 現状の依存関係と到達目標

| 現在の外部命題（`External` 名前空間） | 参照元 | 現在使用する箇所 | 方針Bでの扱い |
| --- | --- | --- | --- |
| `SchlickeweiSubspaceTheorem` | Evertse講義録 Theorem 1.1 | §6、§13–14 | 有理係数・真部分空間版を外部に残し、超平面版への変換を証明 |
| `ShmerkinSmallBallBound` | Shmerkin Theorem 6.2 後半 | §8、§15の例外確率0分岐 | 多項式による指数分離と開球評価を原典に合わせ、現命題への変換を証明 |
| `ShmerkinUsukiStoppedPathBound` | Shmerkin–Usuki v1 Corollary 5.5、Theorem 6.1（定義・Lemma 4.4も参照） | §15.3 | 1次元・固定縮小率・有限分岐のMarkovモデル版を外部に残し、有限メニューの全シフトへの適用を証明 |
| `FiniteMeasureFourierCriterion` | Fourier反転・Plancherel | §8.3、§15.4 | Mathlibから無条件に証明 |

現状の `bernoulli_two_thirds_L2`（および公平な有理縮小率 $1/2<r<1$ の一般定理）は第1・第2・第4の3件を、非整数底のShannon十分性および全有理縮小率の統合定理は4件すべてを受け取る。非整数底の既存の必要方向・臨界等号排除と整数底の定理群は4件の外部命題に依存しない。

目標は、前者の外部入力を原典に近い2件、後者を3件にすること。外部命題は引き続き `Prop` として定義し、証明の引数として扱う。新たな独自公理を宣言しない。`ShmerkinDimensionFormula` は現ファイルに別途定義されているが、現主定理の4件の引数には含まれないため、今回これを新たな必須入力にはしない。

## 3. Schlickeweiの部分空間定理

**出典**：Jan-Hendrik Evertse, [*The p-adic Subspace Theorem*](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf), May 2011, Theorem 1.1（Schlickewei, 1977の結果）。PDFの紙面で $k\ge n\ge2$（講義録では形式の個数を $r$ と表記）を確認した。

### 原典と現命題

原典では各素点 $v\in S=\{\infty,p_1,\ldots,p_t\}$ に一般の位置にある $k$ 個の代数的係数線形形式 $L_{i,v}$ を取り、原始整数ベクトル $x$ について

$$
\prod_{v\in S}\left|\prod_{i=1}^k L_{i,v}(x)\right|_v
\le C\|x\|^{k-n-\delta}
$$

の解が有限個の $\mathbb Q^n$ の真部分空間の和集合に含まれることを保証する。

現命題は $k=n$、有理係数、$H(x)=\max_i|x_i|$、$\delta=\varepsilon>0$ に特化し、結論を有限個の非零有理線形形式の核の和集合にしている。$p$ 進絶対値は固定Mathlibの [PadicNorm.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Padics/PadicNorm.lean) の標準的な `padicNorm` を用いる。

### 外部入力に残すものと追加証明

新しい命題名（仮）を `External.SchlickeweiSource` とする。$k=n$、有理係数での特殊化を保持し、結論を原典に合わせて有限個の真部分空間（`Submodule ℚ (Fin n → ℚ)`）による被覆にする。

追加証明では次を扱う。

- 有限次元の真部分空間 $V$ に対し、非零線形形式 $L$ で $V\subseteq\ker L$ となるものが存在すること。
- 有限個の部分空間から有限個の非零形式を選び、現入力の結論を導くこと。
- 原典寄りの積の書き方、ノルム、原始性などを変更する場合は、それらの一致・必要な定数の変換を証明すること。

原典の一般の位置が $k=n$ で一次独立性になること、有理係数を各局所体に埋め込んでも係数行列の行列式が非零のままであることは、この有理係数版を採用する根拠として記録する。素数集合が空である場合も許容されることを確認し、必要なら座標形式を持つ有限素点を追加する議論を明記する。

目標型（名前は仮）：

~~~lean
theorem schlickeweiSubspaceTheorem_of_source
    (source : External.SchlickeweiSource) :
    External.SchlickeweiSubspaceTheorem
~~~

## 4. Shmerkinの小球評価

**出典**：Pablo Shmerkin, *On Furstenberg's intersection conjecture, self-similar measures, and the L^q norms of convolutions*, [arXiv:1609.07802v3](https://arxiv.org/pdf/1609.07802v3)（2018-11-21版、2019年刊行）、§6.2 Definition 6.1、Theorem 6.2（PDF 47ページ）および§1.8の開球の記号。

### 原典と現命題

有限離散確率分布 $\Delta$、縮小率 $0<r<1$、$\mu=*_{j\ge0}S_{r^j}\Delta$ とする。$E=\operatorname{supp}\Delta$ とし、指数分離は、ある $R>0$ に対し無限に多くの $n$ で、$E-E$ を係数集合とする次数 $n$ 以下のすべての非零多項式 $P$ が

$$
|P(r)|\ge r^{Rn}
$$

を満たすこと。Theorem 6.2の後半から、$M_*=\max_d\Delta(\{d\})$ とすると、

$$
0<\alpha<\min(\log M_*/\log r,1)
\quad\Longrightarrow\quad
\mu(B(x,h))\le h^\alpha
$$

が全 $x$ と十分小さい全 $h>0$ に一様に成立する（$B$ は開球）。

現命題は、有限有理得点の `PMF` を使い、指数分離を正確率の異なる長さ $N$ の語の和の差が $c^N$ 以上という条件で表す。さらに、$M_*\le M\le1$ の任意の上界 $M>0$ で指数を評価し、結論の区間を閉区間に変更している。

### 外部入力に残すものと追加証明

`External.ShmerkinTheorem62`（仮）では、原典の多項式による分離と実際の最大原子質量、開球評価を採用する。有理得点・斉次系に特化してよい。原典は小球評価そのものを明示しているため、次元公式全体の形式化は不要。

追加証明の要点は以下。

1. 確率0の得点を除いた台を構成し、正確率語との対応、確率測度と無限和の法則の保存を示す。必要なら台が1点の自明な場合を別処理する。
2. 長さ $N$ の分離から次数 $n=N-1$ 以下の多項式の分離を導く。係数を正確率得点の差として表し、非零多項式から異なる語を得る。例えば $R=2\log c/\log r>0$ とすれば $n\ge1$ で $r^{Rn}=c^{2n}\le c^{n+1}$。
3. $\log r<0$ を考慮して $\log M_*/\log r\ge\log M/\log r$ を示す。
4. $\alpha<\beta<\min(\log M/\log r,1)$ を選び、$[x-h,x+h]\subset B(x,2h)$ と $(2h)^\beta\le h^\alpha$（十分小さい $h$）により、定数1・中心 $x$ に一様な現閉区間評価を得る。
5. 原典版で無限畳み込みを使う場合は、既存の `seriesLaw`（独立積測度の押し出し）との一致を示す。

目標型：

~~~lean
theorem shmerkinSmallBallBound_of_source
    (source : External.ShmerkinTheorem62) :
    External.ShmerkinSmallBallBound
~~~

## 5. Shmerkin–Usukiの停止経路評価

**出典**：Pablo Shmerkin, Shunsuke Usuki, [*Markov-driven self-similar measures and non-homogeneous slicing*, arXiv:2611.00962v1](https://arxiv.org/html/2611.00962v1)（2026-10-31、参照版を固定）。Definition 1.1、§2.2–2.4、式 (4.1) と Lemma 4.4、Definition 5.1、式 (5.4)、Corollary 5.5、Definition 6.4、Theorem 6.1。

本項で最も多くの新規実装が必要となる。参照先は新しいプレプリントであり、その証明自体の独立検証は本計画の対象外である。

### 原典と現命題

原典の1次元Markov自己相似モデルについて、停止経路の分布 $P_x^{[m]}$、最悪 $L^q$ スペクトル $T_{\mathcal X}(q)$ を用いる。Corollary 5.5では $q$-非飽和性と劣指数的な停止端点数から $L^q$ flattening が得られる。Theorem 6.1の一様指数分離の場合と組み合わせると、純原子的遷移のモデルで

$$
T_{\mathcal X}(q)\ge
\liminf_{m\to\infty}\inf_{x\in X}
\frac{-\log_2\|P_x^{[m]}\|_q^q}{m}
$$

が得られる。1次元の非飽和条件は $T_{\mathcal X}(q)<q-1$ である。

現命題は、有限メニュー $\mathcal M$（各要素は有限有理得点集合 $D$ 上の確率分布）と全シフト $\Omega=\mathcal M^{\mathbb N_0}$ の場合に特化している。$\omega=(p_j)_j$ に対する独立和の測度を $\mu_\omega$ として、

$$
E_m(\omega)=\sum_{I\in\mathcal D_m}\mu_\omega(I)^q,\quad
T(q)=\liminf_{m\to\infty}\frac{-\log_2\sup_\omega E_m(\omega)}m.
$$

ここで $\mathcal D_m$ は長さ $2^{-m}$ の左閉右開の二進区間による分割。停止語長と停止経路エネルギーは

$$
N_m=\left\lfloor \frac{m\log 2}{\log(1/r)}\right\rfloor+1,\quad
A_m(\omega)=\sum_{w\in D^{N_m}}
\left(\prod_{j<N_m}p_j(w_j)\right)^q.
$$

一様な語長での指数分離と $T(q)<q-1$ を仮定し、

$$
\liminf_m\frac{-\log_2\sup_\omega A_m(\omega)}m\le T(q)
$$

を外部入力として受け取っている。

### 外部入力に残す範囲

`External.ShmerkinUsukiSource`（仮）は、1次元・固定縮小率・コンパクト距離空間上の有限分岐Markovモデルに対する上の結論を記述する。原典の停止経路・端点成長・分離の定義を採用する。これらの仮定を満たす任意のモデルに対する命題とし、全シフトや `stoppedEnergy` に固有の性質を外部入力に混ぜない。

Corollary 5.5 と Theorem 6.1 の組合せとして扱うことを明記する。式 (4.1) の極限の存在については原典 Lemma 4.4 を参照する。最悪スペクトルを `liminf` で定義する場合は、原典の極限と一致する理由を記録する（必要なら極限の存在に対応する原典の結果も明示的に取り扱う）。別々の命題として記述する設計も許容するが、仮定や追加の帰結を隠さない。

一般の可変縮小率・高次元の射影やtransversality条件の実装は不要。

### 追加証明 A：Markovモデルの構成

原典の符号化は初期状態の得点を含むことに注意する。次の構成で、既存の全シフトモデルと照合する。

$$
X=\Omega\times D,\qquad
P_{(\omega,d)}=\sum_{e\in D}p_0(e)\delta_{(\sigma\omega,e)},\qquad
\pi(\omega,d)=d,\quad \lambda(\omega,d)=r.
$$

$\sigma$ は左シフト。コンパクト距離空間、可測性、遷移確率の有限支持、初期状態を固定した有限・無限経路の確率測度を構築する。遷移核・停止経路の分布を既存の積測度に対応させ、経路の得点和の押し出し測度が

$$
\mu_{(\omega,d)}=\operatorname{Law}(d+rX_\omega),\quad X_\omega\sim\mu_\omega
$$

であることを証明する。原典の有界台については必要な一様有界性を示し、正規化する設計を採るならそのアフィン変換も明示する。

### 追加証明 B：スペクトルの一致

固定アフィン変換 $y\mapsto d+ry$ により二進区間の各逆像と元の二進区間が交わる個数は、$m,\omega,d$ に依存しない定数で抑えられる。有限和の $q>1$ に対する冪不等式を両方向に適用して、一様な $C\ge1$ について

$$
C^{-1}E_m(\omega)\le E_m^{\mathcal X}(\omega,d)\le CE_m(\omega)
$$

を示す。全状態での上限と対数を取り $m$ で割ると差は $O(1/m)$ なので、最悪スペクトルの一致を得る。対数の底、二進区間の端点、エネルギーの正値性・有界性、上限および極限の操作も確認する。

### 追加証明 C：停止時刻、経路確率および端点数

原典の停止条件は厳密な $r^n<2^{-m}$ なので、初めて成立する正の整数 $n$ は現 `stoppingLength` と一致する。停止経路

$$
(\omega,d),(\sigma\omega,w_0),\ldots,
(\sigma^{N_m}\omega,w_{N_m-1})
$$

の確率が $\prod_{j<N_m}p_j(w_j)$ であることを示す。経路を得点和で集約しないことが重要である。これで $\|P^{[m]}_{(\omega,d)}\|_q^q=A_m(\omega)$ を得る。停止時の縮小率は $r^{N_m}$、終状態は $(\sigma^{N_m}\omega,w_{N_m-1})$ なので、固定初期状態からの可能な端点と縮小率の組の個数は高々 $|D|$。劣指数的端点成長を導く。

### 追加証明 D：語長から停止尺度への指数分離

現仮定が与える分離スケールは語長 $N$ であり、原典は停止時の二進尺度 $m$ である。任意の十分大きい分離語長 $N$ について

$$
L=\log_2(1/r)>0,\quad m_N=\lceil NL\rceil-1
$$

と選ぶと、$m_N\to\infty$、$NL-1\le m_N<NL$、停止語長 $k=N_{m_N}\le N$ が成立する。異なる長さ $k$ の正確率語に同じ正確率の末尾を追加して長さ $N$ に延長する。差は変わらないので、和の差が $c^N$ 以上である。初期状態の固定得点を含む原典の停止経路の距離は $rc^N$ 以上。$N\le(m_N+1)/L$ から十分大きな固定 $R_0>1$ を取ると $rc^N\ge2^{-R_0m_N}$ が成り立つ。停止経路の分割を1クラスとし、原典 Definition 6.4 の条件を得る。

### 追加証明 E：引用定理の適用

1次元の非飽和条件 $T(q)<q-1$ と以上の条件を原典版の外部命題に渡す。停止経路エネルギーの一致、および $-\log$ の単調減少性による $\inf(-\log A_m)=-\log\sup A_m$ を用いて、現命題そのものを導く。有限メニューでは各 $m$ に対する $A_m$ は有限個の接頭辞にしか依存しないため、最大値の存在も利用できる。

目標型：

~~~lean
theorem shmerkinUsukiStoppedPathBound_of_source
    (source : External.ShmerkinUsukiSource) :
    External.ShmerkinUsukiStoppedPathBound
~~~

## 6. 有限測度のFourier判定

**参照元**：Jan van Neerven, [*Functional Analysis*](https://fa.ewi.tudelft.nl/~neerven/FA/JvN-Functional_Analysis.pdf), §5.5、Theorem 5.20（Fourier反転）、Theorem 5.25（Plancherel）。既存リポジトリは個別の論文の定理番号を引用せず、Plancherelの帰結として記載している。今回は参照用にこれらを挙げる。

固定Mathlibの [Fourier/LpSpace.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/LpSpace.lean) と [Fourier/Inversion.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/Inversion.lean) に $L^2$ Fourier変換、等長性、内積公式、反転公式が存在する。特性関数の規約については [CharacteristicFunction/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean) を参照。

### 現命題と追加証明

有限正Borel測度 $\mu$ に対して、

$$
\varphi_\mu(t)=\int e^{itx}\,d\mu(x),\qquad
\varphi_\mu\in L^2(\mathbb R)
\quad\Longrightarrow\quad
\exists f\ge0,\quad f\in L^2,\quad \mu=f\,dx.
$$

これは通常の関数のPlancherel定理を有限測度へ適用する議論を要する。

- $\widehat\mu(\xi)=\varphi_\mu(-2\pi\xi)$ という規約の対応を示し、周波数の拡大縮小による $L^2$ 性の保存を証明する。
- $L^2$ Fourier変換の全射性を使い、逆変換 $g\in L^2$ を構成する。
- 滑らかなコンパクト台の試験関数 $\psi$ の反転公式、Fubini、Plancherelの内積公式から
  $\int\psi\,d\mu=\int\psi g\,dx$ を得る。
- 局所可積分性、試験関数による測度の一意性、および $\mu$ の正値性から、虚部が零・実部が非負であることをほとんど至る所で示す。Borel可測な非負有限値の代表元を選び、`volume.withDensity` と `MemLp` で表された現結論を導く。
- Mathlib APIの事情によっては、Gaussian近似や温和超関数などを使う同値な証明方法を採用してよい。いずれの場合も現命題の全一般性を維持し、未証明の外部命題を追加しない。

目標型：

~~~lean
theorem finiteMeasureFourierCriterion :
    External.FiniteMeasureFourierCriterion
~~~

## 7. 実装順序・完了条件

下記の行数は自然言語の導出と既存APIを踏まえた粗い見積もりであり、実装により変動する。

| Phase | 作業 | 追加規模の概算 |
| --- | --- | ---: |
| 1 | Fourier判定の完全証明 | 1,000–3,000行 |
| 2 | Schlickewei原典版と接続 | 200–600行 |
| 3 | Shmerkin原典版と接続 | 400–1,000行 |
| 4 | Shmerkin–Usukiの1次元Markovモデル（構成、測度、スペクトル、停止経路） | Phase 5と合わせて3,000–7,000行 |
| 5 | 一様分離・端点数・外部結果の適用と統合 | 同上 |

各Phaseを独立したコミット単位に分け、既存定理と新規の接続補題の両方が使用可能な状態を保つ。各Phaseの作業開始時に原典版の命題とその引用範囲を再確認する。原典版との接続が完成していない場合、未証明の外部入力を増やして完了扱いにしない。

Phase 3終了時の例（定理名・命題名は仮）：

~~~lean
theorem bernoulli_two_thirds_L2_of_sources
    (subspace : External.SchlickeweiSource)
    (shmerkin : External.ShmerkinTheorem62) :
    HasSquareIntegrableDensity bernoulliTwoThirds
~~~

公平な全有理縮小率 $1/2<r<1$ の $L^2$ 密度と絶対連続性も同様の型にする。

Phase 5終了時の例：

~~~lean
theorem rational_absolutelyContinuous_iff_of_sources
    (subspace : External.SchlickeweiSource)
    (shmerkin : External.ShmerkinTheorem62)
    (usuki : External.ShmerkinUsukiSource)
    (S : RationalSystem) :
    S.law ≪ volume ↔
      (S.a = 1 ∧ S.h = S.chi) ∨
      (1 < S.a ∧ S.chi < S.h)
~~~

密度の存在・特異性の統合定理、および非整数底モデルでの同値性についても同じ外部依存への置換を行う。整数底の定理群は外部入力を取らないまま保つ。既存の命題と定理を利用したラッパーを追加する方式でよい。

完了条件：

- [ ] 各外部入力の原典・版・定理番号、特殊化の根拠、定義の対応が記録されている。
- [ ] 新しい外部命題から現命題への3件の含意がLeanで証明されている。Fourier判定は外部引数なしで証明されている。
- [ ] 上記の最終定理の型・モデルの定義・証明する範囲に弱化がない。整数底の外部依存なしの結果および既存の定理が維持されている。
- [ ] `sorry`、`admit`、独自公理、検証を迂回する `native_decide` などを追加していない。
- [ ] `MainStatements.lean`、`VerifyAxioms.lean` に新規の接続定理および最終定理が登録され、明示的な外部引数が確認できる。`#print axioms` の依存は既存の標準公理の範囲。
- [ ] 指定された `lean_miscellaneous_1` 環境で `lake build`、`lake env lean MainStatements.lean`、`lake env lean VerifyAxioms.lean` が成功する。
- [ ] `PROGRESS.md` に完成・未完成・外部依存の区別が反映され、第三者が確認すべき外部命題が明確になっている。

本計画書の追加時点では、上記の実装・ビルド・検証は未実施である。

## 付録：基準コミットの現在の外部命題

下記は [基準コミットの ExternalResults.lean](https://github.com/constantpi/RationalSelfSimilarMeasures/blob/30251b6fd6bc228fddfd2b691912dc2d3035f58f/RationalSelfSimilarMeasures/ExternalResults.lean) からの抜粋である。補助定義も同ファイルを参照のこと。外部入力の現状を変更するものではない。

### `External.SchlickeweiSubspaceTheorem`

```lean
def SchlickeweiSubspaceTheorem : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (primes : Finset ℕ), (∀ p ∈ primes, Nat.Prime p) →
    ∀ (arch : Fin n → ((Fin n → ℚ) →ₗ[ℚ] ℚ))
      (padic : ℕ → Fin n → ((Fin n → ℚ) →ₗ[ℚ] ℚ)),
    LinearIndependent ℚ arch → (∀ p ∈ primes, LinearIndependent ℚ (padic p)) →
    ∀ (C ε : ℝ), 0 < C → 0 < ε →
    ∃ forms : Finset ((Fin n → ℚ) →ₗ[ℚ] ℚ), (∀ L ∈ forms, L ≠ 0) ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd (fun i => (x i).natAbs) = 1 →
        ((∏ i, |(evaluation (arch i) x : ℝ)|) *
            ∏ p ∈ primes, ∏ i, (padicNorm p (evaluation (padic p i) x) : ℝ)) ≤
          C * (height x) ^ (-ε) →
        ∃ L ∈ forms, evaluation L x = 0
```

### `External.ShmerkinSmallBallBound`

```lean
def ShmerkinSmallBallBound : Prop :=
  ∀ (D : Finset ℚ) (r : ℝ) (p : PMF D), 0 < r → r < 1 →
    UniformExponentialSeparation D r ({fun _ => p} : Set (ℕ → PMF D)) →
    ∀ (M α : ℝ), 0 < M → M ≤ 1 → (∀ d : D, (p d).toReal ≤ M) →
      0 < α → α < min (Real.log M / Real.log r) 1 →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ x h : ℝ, 0 < h → h < h₀ →
        ((seriesLaw D r (fun _ => p)) (Icc (x - h) (x + h))).toReal ≤ h ^ α
```

### `External.ShmerkinUsukiStoppedPathBound`

```lean
def ShmerkinUsukiStoppedPathBound : Prop :=
  ∀ (D : Finset ℚ) (r : ℝ) (menu : Finset (PMF D)),
    0 < r → r < 1 → menu.Nonempty → UniformExponentialSeparation D r (fullShift menu) →
    ∀ q : ℝ, 1 < q → worstSpectrum D r q menu < q - 1 →
      liminf (fun m : ℕ =>
        -Real.log (sSup ((stoppedEnergy D r q m) '' fullShift menu)) /
          ((m : ℝ) * Real.log 2)) atTop ≤ worstSpectrum D r q menu
```

### `External.FiniteMeasureFourierCriterion`

```lean
def FiniteMeasureFourierCriterion : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → MemLp (charFun μ) 2 volume →
    HasSquareIntegrableDensity μ
```
