# Entropy and densities of rational self-similar measures

[日本語版](PROOF.ja.md) · [Lean theorem statements](MainStatements.lean)

## Model and results

Let $r=a/b\in(0,1)$, where $a$ and $b$ are coprime positive integers. Let $D_0,D_1,\ldots$ be independent with the same probability law on a finite subset of $\mathbb Q$. Write $X=\sum_{j\ge0}r^jD_j$, $\mu=\operatorname{Law}(X)$, and $S_n=\sum_{j<n}r^jD_j$. If $p_n(s)=\mathbb P(S_n=s)$, define

$$
H_n=-\sum_s p_n(s)\log p_n(s),\qquad
Q_n=\sum_s p_n(s)^2,\qquad
h=\lim_{n\to\infty}H_n/n,\quad
h_2=\lim_{n\to\infty}(-\log Q_n)/n,\quad
\chi=\log(b/a).
$$

All logarithms in these rates are natural. The sums are over distinct prefix values, with masses added before computing entropy. Zero-mass terms contribute zero. Independence and aggregation give subadditivity for both entropy sequences, so the rates exist and equal the corresponding infima over $n\ge1$. See [Entropy.lean](RationalSelfSimilarMeasures/Entropy.lean) and [IntegerBaseModel.lean](RationalSelfSimilarMeasures/IntegerBaseModel.lean).

| Ratio | Lebesgue probability density exists exactly when | Singular exactly when | Additional density result |
|---|---|---|---|
| $a=1$ | $h=\chi$ | $h<\chi$ | At equality the density belongs to $L^\infty$ and $L^2$. |
| $a>1$ | $h>\chi$ | $h\le\chi$ | If $h_2>\chi$, the density belongs to $L^2$. |

For noninteger bases the $L^2$ statement is a sufficient condition. The Shannon equivalence characterizes the existence of an $L^1$ probability density.

The integer-base row and the necessity of strict inequality for $a>1$ are proved in Lean with Mathlib. The Shannon sufficiency for $a>1$ takes the three external results below as arguments. The collision-entropy sufficiency uses only Schlickewei and Shmerkin. In particular, for fair digits $0,1$ and rational $1/2<r<1$, distinct words have distinct prefix sums by the rational-root theorem. Thus $Q_n=2^{-n}$, $h_2=\log 2>\chi$, and the law, including at $r=2/3$, has an $L^2$ density under those two inputs. See [BernoulliConvolution.lean](RationalSelfSimilarMeasures/BernoulliConvolution.lean) and [SourceTheorems.lean](RationalSelfSimilarMeasures/SourceTheorems.lean).

The formal statements use `S.HasDensity` for a nonnegative Lebesgue probability density representing `S.law`. The $L^2$ statement additionally requires `MemLp` at exponent $2$. The main declarations are `rational_hasDensity_iff_of_sources`, `rational_absolutelyContinuous_iff_of_sources`, `rational_singular_iff_of_sources`, `entropyDensityEquivalence_of_sources`, and `collisionEntropySufficiency_of_sources`. See [MainStatements.lean](MainStatements.lean) and [VerifyAxioms.lean](VerifyAxioms.lean).

## Strict necessity for a noninteger base

Write $X=S_n+r^nX'$ in distribution, with the independent tail $X'$ having law $\mu$. Under absolute continuity the affine conditional densities of $X$ given $S_n$ give $I(S_n;X)=n\chi$. The proof uses a density/Kullback–Leibler calculation with truncated logarithms. This gives $n\chi\le H_n$. After clearing the denominators of the scores, the residue of $b^{n-1}S_n$ modulo $a^n$ is distinguishable in sufficiently long finite prefixes. The resulting entropy bound for those residues makes their conditional entropy given $X$ zero at $h=\chi$. See [PrefixDensity.lean](RationalSelfSimilarMeasures/PrefixDensity.lean) and [ResidueEntropy.lean](RationalSelfSimilarMeasures/ResidueEntropy.lean).

Distinct prefix values with the same residue already have a lattice separation. Prefix values with different residues cannot be within $\eta r^n$ of one another, for a fixed $\eta>0$. Indeed, a small translation of the positive-density set overlaps it in positive Lebesgue measure, so both residue labels would have positive conditional probability on a set of positive measure. The separation and the entropy lower bound give $(b/a)^n\le |\operatorname{supp}S_n|\le C(b/a)^n$. An integer matrix counts these supports using a finite automaton for equality of words. The two-sided growth bound forces $b/a$ to be a root of the monic characteristic polynomial, using the associated recurrence. A rational algebraic integer is an integer, contradicting $a>1$. Pure type then gives singularity at equality. See [Necessary.lean](RationalSelfSimilarMeasures/Necessary.lean), [WordCount.lean](RationalSelfSimilarMeasures/WordCount.lean), [Recurrence.lean](RationalSelfSimilarMeasures/Recurrence.lean), and [PureType.lean](RationalSelfSimilarMeasures/PureType.lean).

## Fourier proof of the $L^2$ sufficient condition

1. Smoothing the squared digit characteristic function by a small positive mask gives a periodic nonnegative potential $G$ after taking a negative logarithm. The potential has a quadratic lower bound in the distance to the integer lattice in the normalized frequency variable. From $h_2>\chi$, select separated score blocks with maximum atom strictly smaller than the block contraction. Apply Shmerkin's small-ball estimate to the thinned block law. A Gaussian Fourier identity converts this estimate into the required integral growth bound (P), uniformly in the interval center. See [PositiveMask.lean](RationalSelfSimilarMeasures/PositiveMask.lean), [ThinnedBlock.lean](RationalSelfSimilarMeasures/ThinnedBlock.lean), and [Section8Growth.lean](RationalSelfSimilarMeasures/Section8Growth.lean).
2. The rounded integer orbit of the expanding frequency map has arbitrarily many nonzero errors on proportional index windows, uniformly over admissible starting points and rounding parameters. The sparse error identity, the subspace theorem, and the exclusion of a fixed linear relation between separated exponents prove this. A deterministic packing argument bounds the contribution of late candidate positions, and a predictor bounds the conditional entropy there by cross-entropy. See [OrbitSubspace.lean](RationalSelfSimilarMeasures/OrbitSubspace.lean), [OrbitUniformGrowth.lean](RationalSelfSimilarMeasures/OrbitUniformGrowth.lean), [OrbitPacking.lean](RationalSelfSimilarMeasures/OrbitPacking.lean), and [OrbitEntropyLocalization.lean](RationalSelfSimilarMeasures/OrbitEntropyLocalization.lean).
3. Overlay independent rounded orbits with controlled shifts. Average the overlaps over shifts with the candidate sets fixed beforehand and use the resulting local entropy bounds on a partition of the full interval. A distribution of cell representatives weighted by the exponential potential converts the entropy bound into an integral estimate. The uniform error count absorbs the polynomial loss and yields summability (S). Comparison of the positive mask and the original Fourier product now gives $\widehat\mu\in L^2$. The finite-measure Fourier criterion supplies the density. See [OrbitLocalEntropy.lean](RationalSelfSimilarMeasures/OrbitLocalEntropy.lean), [OrbitGlobalEntropy.lean](RationalSelfSimilarMeasures/OrbitGlobalEntropy.lean), [PotentialSummation.lean](RationalSelfSimilarMeasures/PotentialSummation.lean), and [CollisionSufficiency.lean](RationalSelfSimilarMeasures/CollisionSufficiency.lean).

## Shannon sufficiency

Normalize the rational digits and choose independent separated blocks. Split the block distribution according to whether the block value has unusually large mass. When the exceptional probability is zero, the block maximum atom bounds its collision probability, and the collision-entropy result applies to the block law.

When the exceptional probability is positive, condition on the sequence of block types. The ordinary and exceptional block laws give two positive Fourier masks. The admissible blocks of environments give a finite menu of score laws. Their atom bounds and uniform exponential separation, together with the stopped-path inequality of Shmerkin–Usuki, force the worst $L^q$ spectrum to be at least $q-1$ for $q>1$. This yields uniform small-ball estimates with every exponent below one and hence the conditioned integral growth bound (P′).

The two-potential entropy estimate bounds the information in exceptional blocks by predicting past errors from future data and counting grouped exceptional positions. The local shift estimates and the global entropy bound yield the required summability for a small positive moment of the conditional Fourier integral. Finiteness of that moment gives $L^2$ densities for almost every conditional law. Their mixture is absolutely continuous, proving the existence of a Lebesgue probability density. See [Section13ExceptionBound.lean](RationalSelfSimilarMeasures/Section13ExceptionBound.lean), [Section14Main.lean](RationalSelfSimilarMeasures/Section14Main.lean), [Section15Growth.lean](RationalSelfSimilarMeasures/Section15Growth.lean), and [Section15Main.lean](RationalSelfSimilarMeasures/Section15Main.lean).

## Integer bases

For $r=1/b$, the fractional part of a rescaled copy of $X$ has a law invariant under multiplication by $b$ modulo one. Its entropy in the $b$-adic partition of depth $n$ differs from $H_n$ by a bounded amount and is at most $n\log b$. At $h=\log b$, subadditivity forces equality at every depth. The equal cell probabilities determine the uniform law on $[0,1)$, which bounds the rescaled real-line law by Lebesgue measure and yields a bounded density. Conversely, under absolute continuity, truncating the fractional-part density below a finite upper bound on a set of mass arbitrarily close to one forces the partition entropy rate to be $\log b$. Pure type settles the strict subcritical case. See [IntegerBaseFractional.lean](RationalSelfSimilarMeasures/IntegerBaseFractional.lean) and [IntegerBaseEquivalence.lean](RationalSelfSimilarMeasures/IntegerBaseEquivalence.lean).

## External inputs and the Lean bridges

- **`External.SchlickeweiSource`.** Evertse's May 2011 notes, Theorem 1.1 (Schlickewei, 1977). The Lean statement takes rational coefficients, exactly as many forms as variables and a finite set of rational primes. General position becomes linear independence, the height is the maximum absolute coordinate, and the proper rational subspace conclusion is retained. The Lean bridge chooses a nonzero rational form vanishing on each subspace. The restriction of the published theorem to this rational-coefficient case is the cited input. [Evertse, *The p-adic Subspace Theorem*](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf) · [SchlickeweiSource.lean](RationalSelfSimilarMeasures/SchlickeweiSource.lean)
- **`External.ShmerkinTheorem62`.** Shmerkin, arXiv:1609.07802v3, Definition 6.1 and the small-ball part of Theorem 6.2. The input uses one fixed contraction and a finite rational score law, the actual maximum atom, polynomial exponential separation on the positive support, and open balls. Lean converts word separation to polynomial separation, allows an upper bound for the maximum atom, and obtains the required closed intervals by taking a larger admissible exponent and a smaller radius threshold. [Shmerkin, *On Furstenberg’s intersection conjecture, self-similar measures, and the $L^q$ norms of convolutions*](https://arxiv.org/pdf/1609.07802v3#page=47) · [ShmerkinSource.lean](RationalSelfSimilarMeasures/ShmerkinSource.lean)
- **`External.ShmerkinUsukiSource`.** Shmerkin–Usuki, arXiv:2611.00962v1, Lemma 4.4 for existence of the worst-spectrum limit, Corollary 5.5 for flattening, and Theorem 6.1 for the stopped-path bound. The input combines these results for dimension one, a fixed contraction, a compact metrizable phase space, and finitely supported transition laws. The condition $T(q)<q-1$ is the one-dimensional form of unsaturation on lines. The statement keeps subexponential endpoint growth and exponential separation within partition classes (Definitions 5.1 and 6.4). It uses bounded supports as allowed in §2.3. Lean constructs the full-shift Markov kernel, places the initial digit at time zero, and matches its law with an affine image of the independent series. The first strict crossing is $\lfloor m\log 2/\log(1/r)\rfloor+1$. Lean compares the dyadic spectra, matches stopped masses with word masses, bounds endpoint counts by the number of digits and transfers separation from word lengths to stopping scales with one partition class. [Shmerkin–Usuki, *Markov-driven self-similar measures and non-homogeneous slicing*](https://arxiv.org/html/2611.00962v1) · [ShmerkinUsukiSource.lean](RationalSelfSimilarMeasures/ShmerkinUsukiSource.lean)

To compare the two conventions, let $E_m(\nu)=\sum_{I\in\mathcal D_m}\nu(I)^q$ for the half-open dyadic intervals, and let $P_x^{[m]}$ be the stopped path law at state $x$. The input uses the following spectrum and subcritical inequality, with base-two logarithms:

$$
T(q)=\lim_{m\to\infty}\frac{-\log_2\sup_x E_m(\mu_x)}{m},
\qquad
\liminf_{m\to\infty}\inf_x
  \frac{-\log_2 \sum_z P_x^{[m]}(\{z\})^q}{m}\le T(q).
$$

The sum is over stopped paths. In the full-shift application each positive-mass path corresponds to one positive-mass word, and its probability is the product of its digit probabilities. The two-sided affine comparison changes the logarithm of the dyadic energy by a bounded amount uniformly in the state and scale. These two facts identify the quantities in the source inequality with the finite-menu quantities used in Lean. [DyadicAffineEnergy.lean](RationalSelfSimilarMeasures/DyadicAffineEnergy.lean) · [FixedRatioMarkov.lean](RationalSelfSimilarMeasures/FixedRatioMarkov.lean)

The three source statements are explicit Lean proposition arguments. Their cited mathematical proofs are external to this development. The bridges from them to the hypotheses used above are Lean theorems. `finiteMeasureFourierCriterion` is proved in Lean using Mathlib's Plancherel isometry and Fourier inversion: the $L^2$ inverse transform represents the measure on smooth tests, and measure uniqueness and positivity give a nonnegative density. [FiniteMeasureFourier.lean](RationalSelfSimilarMeasures/FiniteMeasureFourier.lean)
