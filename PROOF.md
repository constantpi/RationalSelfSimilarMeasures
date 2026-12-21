# Entropy and densities of rational self-similar measures

[日本語版](PROOF.ja.md) · [Detailed proof](#detailed-proof) · [Lean theorem statements](MainStatements.lean)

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

The integer-base row and the necessity of strict inequality for $a>1$ are proved in Lean with Mathlib. The Shannon sufficiency for $a>1$ takes the three external results below as arguments. The collision-entropy sufficiency uses only Schlickewei and Shmerkin. In particular, for fair digits $0,1$ and rational $1/2<r<1$, distinct words have distinct prefix sums by reducing the integerized sum modulo $b$ and peeling off the last digit. Thus $Q_n=2^{-n}$, $h_2=\log 2>\chi$, and the law, including at $r=2/3$, has an $L^2$ density under those two inputs. See [BernoulliConvolution.lean](RationalSelfSimilarMeasures/BernoulliConvolution.lean) and [SourceTheorems.lean](RationalSelfSimilarMeasures/SourceTheorems.lean).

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

## Detailed proof

We use $H(U|V)$ for the average entropy of the finite conditional laws of $U$. The conditioning variable may have a density. A row of joint masses $q_i$ with sum $Q$ contributes $\sum_i q_i\log(Q/q_i)$, with zero terms interpreted by continuity. The chain rule, concavity, and the log-sum inequality apply to these rows before integration. We will also use the following form of the log-sum inequality. If $q$ is a probability and $w_u>0$ are weights,
$$
H(q)\le \mathbb E_q[-\log w_u]+\log\sum_u w_u .
$$
Equality holds for normalized weights. The same argument with a reference probability gives $D(q\Vert p)\ge0$. Grouping coordinates gives the log-sum inequality for relative entropy under a map, and applying this on joint rows gives its version for a stochastic kernel.

### Entropy rates and pure type

Multiplying all scores by a common denominator preserves prefix masses and just scales the measure. A simultaneous translation of the scores adds a constant to the infinite sum. We may therefore use integer scores in the arithmetic arguments. For a split after $n$ digits write the sum as $s+r^n t$. In a fibre of the addition map two possible suffix values satisfy $t-t'=(s'-s)/r^n\in a^{-n}\mathbb Z$ and $t-t'\in\mathbb Z[1/b]$. They differ by an integer. The suffix values lie in a fixed bounded interval, so the fibre size is at most a constant $C$ independent of both lengths. A deterministic image cannot increase entropy, and conditioning on the image loses at most $\log C$. For the collision probability, the square of a sum of nonnegative terms is bounded below by the sum of squares and above by $C$ times that sum. Thus
$$
H_n+H_m-\log C\le H_{n+m}\le H_n+H_m,\qquad
Q_nQ_m\le Q_{n+m}\le C Q_nQ_m .
$$
Subadditivity gives both limits, and iterating the reverse inequalities at multiples of $n$ gives the finite bounds $(H_n-\log C)/n\le h\le H_n/n$ and $(-\log Q_n-\log C)/n\le h_2\le-\log Q_n/n$.

For each score $d$ let $T_d(x)=d+rx$. Independence gives $\mu=\sum_d p(d)(T_d)_*\mu$. Both absolute continuity and singularity are preserved by each $T_d$. The singular parts of the finite sum are supported on a finite union of Lebesgue null sets. Hence the Lebesgue decomposition shows that each part separately satisfies the same fixed point equation. Two finite measures of the same mass satisfying it have the same characteristic function: after iterating $n$ times the difference at frequency $t$ is bounded by the difference at $r^nt$, tending to zero by continuity and equality of the masses at zero. Uniqueness of characteristic functions yields equality of the measures. A nonzero singular part normalized to mass one must therefore equal $\mu$. This proves pure type for both integer and noninteger bases.

### Strict necessity and the noninteger boundary

Assume $\mu=f\,dx$. The joint density of a prefix value $s$ and the observation $x$ is
$$
q_n(s,x)=p_n(s)r^{-n}f((x-s)/r^n),\qquad \sum_s q_n(s,x)=f(x).
$$
On the positive joint law, with $X=S_n+r^nX'$ and $X'$ independent of $S_n$, the log posterior/prior ratio is
$$
\log\frac{q_n(S_n,X)}{p_n(S_n)f(X)}
=n\chi+\log f(X')-\log f(X).
$$
The ratio has integrable logarithm: the expectation of the absolute log posterior is $H(S_n|X)\le\log|\operatorname{supp}S_n|$, and the log prior is integrable. The two logs of $f$ are finite almost surely and have the same law. Clipping both to $[-M,M]$ makes their expected difference zero, and the clipped difference is dominated by the absolute integrable difference because clipping is 1-Lipschitz. Thus $H(S_n|X)=H_n-n\chi$. In particular $\chi\le h$.

Let $R_n$ identify prefix values whose difference is an integer multiple of $r^n$ after integerization. The fibre argument shows that $R_n$ can be recovered from $W=S_n+r^n S'_m$ for every $m$. The chain rule, applied to the density rows above, gives the stronger increment estimate used in Lean:
$$
H(W|X)=H(R_n|X)+H(W|X,R_n)
\ge H(R_n|X)+H(W|X,S_n)
=H(R_n|X)+H(S_m|X).
$$
For the last equality fix $S_n=s$ and change the observation to the tail $X'=(X-s)/r^n$. The conditional law of $(W-s)/r^n$ is then the suffix prefix law observed at $X'$. Iterating at multiples of $n$, substituting the preceding entropy identity, and dividing by the number of increments gives
$$
H(R_n|X)\le n(h-\chi).
\tag{3}
$$
This argument uses the conditional entropy increment rather than requiring convergence of consecutive entropy differences.

If $h=\chi$, the conditional residue has zero entropy. To see the spatial consequence, choose a compact set of positive measure on which $f>0$. Continuity of translations in $L^1$ for its indicator implies that it overlaps all sufficiently small translates in positive measure. If $s,t$ are positive-mass prefixes of different residues and $|(s-t)/r^n|$ is sufficiently small, the two conditional densities are both positive on an affine copy of this overlap. The posterior residue would then have positive entropy there. For equal residues the lattice spacing is already at least $r^n$ in the integerized coordinates. Thus distinct positive-mass prefixes are separated by $\eta r^n$ with $\eta>0$ independent of $n$. Writing $\beta=b/a$, entropy bounds the support from below and separation in a bounded interval bounds it from above:
$$
\beta^n\le |\operatorname{supp}S_n|\le C_1\beta^n .
\tag{5}
$$

For completeness, the support count in (5) is a finite-state word count. Read a pair of words of positive-mass digits from left to right, with differences $d_i$ and carry $c_0=0$, $c_{i+1}=\beta(c_i+d_i)$. The final carry is $\beta^n$ times the difference of the sums. On a pair with equal total sums, every carry is in $\mathbb Z[1/a]$ by the prefix expression and in $\mathbb Z[1/b]$ by the remaining suffix expression. It is therefore an integer, and the suffix bounds its absolute value by $\max|d_i|/(1-r)$. Send any other carry to a failure state and accept exactly at carry zero. Intersect with the finite automaton for a lexicographically smaller second word, project to the first coordinate, determinize, and complement. This accepts exactly one word for each support value. With integer transition counts $M$, the number accepted equals a fixed integer linear functional of $M^n$.

By Cayley–Hamilton that number satisfies the recurrence given by the monic characteristic polynomial $P$. Divide the recurrence by $\beta^n$ and write $v_n=|\operatorname{supp}S_n|/\beta^n$, bounded above and below by positive constants. Summing the divided recurrence for $0\le n<N$ gives $P(\beta)\sum_{n<N}v_n=O(1)$, since shifting the summation by any of the finitely many recurrence offsets changes only a bounded number of bounded terms. Hence $P(\beta)=0$. The rational algebraic integer $\beta$ would be an integer, contradicting $a>1$. Pure type gives singularity whenever $h\le\chi$, and in particular at equality. [ResidueEntropy.lean](RationalSelfSimilarMeasures/ResidueEntropy.lean) · [Necessary.lean](RationalSelfSimilarMeasures/Necessary.lean) · [WordCount.lean](RationalSelfSimilarMeasures/WordCount.lean)

### Integer bases

For $a=1$, choose a denominator $c$ making $cD_j$ integral and put $Y=cX/b$, $Z=\{Y\}$. From $bY=cD_0+Y'$ with $Y'$ a copy of $Y$, multiplication by $b$ modulo one preserves the law of $Z$. Let $E_n=H(\lfloor b^n Z\rfloor)$. The $n+m$ partition label is equivalent to the pair of the $n$ label and the $m$ label of $\{b^nZ\}$. Invariance and subadditivity of joint entropy yield $E_{n+m}\le E_n+E_m$. The identity
$$
\lfloor b^n Z\rfloor
=c b^{n-1}S_n+\lfloor Y'\rfloor-b^n\lfloor Y\rfloor
$$
holds with the suffix copy at time $n$. The first summand is an integer of entropy $H_n$. Modulo $b^n$ it has bounded multiplicity, since its range lies in an interval of length $O(b^n)$. The two floors have uniformly bounded support, so the entropy difference is bounded in both directions by the chain rule. Consequently $h=\inf_{n\ge1}E_n/n\le\log b$.

At equality, $E_n=n\log b$ at every depth. The equality case of the finite maximum entropy bound forces all $b^n$ cells to have mass $b^{-n}$. These partitions determine the Borel measure on $[0,1)$, so $Z$ is uniform. For a Borel set within $[k,k+1)$ translate it by $-k$ and use the law of $Z$ to bound its $Y$-mass by its length. Summing over $k$ gives $\operatorname{Law}(Y)\le dx$. Scaling back gives a bounded probability density, which lies in $L^2$ by $\int f^2\le\|f\|_\infty\int f$.

Conversely, absolute continuity of $Y$ gives absolute continuity of $Z$ by countably many translations. If $f_Z$ is its density, restrict to $\{f_Z\le M\}$ of mass $u>1-\epsilon$, then normalize. Every depth-$n$ cell of this normalized law has mass at most $M/(ub^n)$, so its entropy is at least $n\log b-\log(M/u)$. Concavity gives $E_n$ at least $u$ times this bound. Let $n$ tend to infinity and then $\epsilon$ decrease to zero. This gives $h=\log b$. Apply pure type to obtain the singularity criterion. [IntegerBaseFractional.lean](RationalSelfSimilarMeasures/IntegerBaseFractional.lean) · [IntegerBaseEquivalence.lean](RationalSelfSimilarMeasures/IntegerBaseEquivalence.lean)

### The rounded orbit and the one-potential estimate

Put $\beta=b/a$, $a>1$. A potential is a nonnegative, one-periodic $C^2$ function $G$ with $G(0)=0$ and $G(t)\ge c\|t\|_{\mathbb R/\mathbb Z}^2$ for some $c>0$. Write $F_m(x)=\sum_{j<m}G(\beta^jx)$ and
$$
P_m=\log^+\sup_v\left[\beta^m\int_{v-2}^{v+2} e^{-F_m(x)}\,dx\right].
$$
The growth hypothesis (P) says $P_m=o(m)$, uniformly over interval centers. The required conclusion (S) is that $\sum_{n\ge1}\beta^n\int_1^\beta e^{-(1+\gamma)F_n(x)}dx<\infty$ for every $\gamma>0$.

#### Uniform abundance of errors

For $\alpha\in[1/3,2/3]$ set $y_i=\lfloor\beta^ix+\alpha\rfloor$, $z_i=\beta^ix-y_i$ and $e_i=ay_{i+1}-by_i$. A nonzero $e_i$ is called an event. The errors take values in a fixed finite alphabet because $|z_i|\le2/3$ and $e_i=bz_i-az_{i+1}$. Iteration gives
$$
a^m y_{l+m}=b^m y_l+\sum_{0\le j<m}e_{l+j}a^jb^{m-1-j}.
\tag{9}
$$
Choose an integer $A$ with $(A-1)\log a>\log\beta$. The number of events in $[l,Al)$ tends uniformly to infinity for $1/3\le |x|\le 2b+3$ and admissible $\alpha$. Indeed, a counterexample gives lengths $l\to\infty$ and $m=(A-1)l$ with a bounded number of nonzero terms in (9). Pass to a subsequence with a fixed number of terms and fixed coefficients, and with each successive exponent gap constant or tending to infinity. Combine constant-gap clusters and remove those with coefficient zero. The right side becomes $X_0+\sum_{j=1}^s c_j X_j$ with $X_0=b^m y_l$, $X_j=a^{i_j}b^{m-i_j}$ and fixed nonzero rational $c_j$. Surviving consecutive gaps tend to infinity. If $s=0$, then $a^m$ divides $y_l$, impossible since $|y_l|\asymp\beta^l$ uniformly.

For $s>0$, use all coordinate forms at infinity and at primes dividing $b$. At primes dividing $a$ replace the first coordinate form by $X_0+\sum c_jX_j$, retaining independence because the change has determinant one. The coordinates $X_j$ for $j\ge1$ have product one across these places. For the first form the factor at infinity is $b^m|y_l|$, the product over primes dividing $b$ is at most $b^{-m}$, and the product over primes dividing $a$ is at most $a^{-m}$ by (9). The complete product is at most $|y_l|a^{-m}$, exponentially small in $l$, hence at most a negative fixed power of the height, whose logarithm is $O(l)$. Dividing by the coordinate gcd $g$ multiplies the product by $(\prod_v|g|_v)^{-(s+1)}\le1$ and does not increase height. The subspace theorem therefore gives a fixed nonzero rational linear relation on a further subsequence of the original vectors. Dividing by $b^m$ makes the term in $y_l$ unbounded unless its coefficient vanishes. Dividing next by the first remaining term makes all later terms tend to zero because their exponent gaps diverge. This contradicts its nonzero coefficient. Counting disjoint intervals with $l=A^j$ gives, for the total $k_n$ of events,
$$
\inf_{1\le x\le\beta,\ \alpha\in[1/3,2/3]}k_n(x,\alpha)/\log(n+2)\longrightarrow\infty .
\tag{10}
$$

#### Predicting candidate positions

For a length-$m$ orbit with arbitrary starting point, let $u$ be one past the last event before $i$, or zero. Set $T=\min(m,u+v_a(y_u))$ with $v_a(0)=\infty$, where $v_a$ counts the largest integral power of $a$ dividing its argument. On the zero run $T$ is fixed and $w_i=\min(i-u,T-i)$. These are determined from $y_0$ and the errors strictly before $i$. For any $\epsilon>0$ there is $K$ such that, uniformly,
$$
\sum_{e_i\ne0,\ w_i>K}\log(2+w_i)\le\epsilon k.
\tag{11}
$$
Mark the events on the left. For a mark $i<T$, subtract the integer reference orbit $\beta^{j-u}y_u$ through $T$. Starting just after $i$ leaves a real starting point $\beta z_i=e_i/a+z_{i+1}$ of modulus between $1/3$ and $2\beta/3$, because $a\mid y_i$ and $e_i/a$ is a nonzero integer. Integer translation preserves rounding and the new errors agree with the old ones. Hence for $s=R^j$, $R>8A+8$, and $4As\le w_i$, the window $[i+1+s,i+1+As)$ has at least $f(s)$ events with $f(s)\to\infty$ uniformly. Enlarge it to $[i+s/2,i+(2A+2)s]$. Windows with no other mark in the enlargement are mutually disjoint: at the same scale centers are at least $4As$ apart by the preceding zero run, and at different scales an intersection puts the smaller-scale center in the larger enlargement.

For the other windows, choose another mark in the enlargement. Here is the packing bound used to count the resulting pairs. Let $N(t)$ be the largest size of a $t$-separated subset of the full mark set. At scale $s$ use radii $s/R$ and $Rs$. Take a maximal-size $Rs$-separated set. At least one endpoint of each pair is at distance $\ge s/R$ from it: otherwise the two endpoints are either too close to each other, or too far apart, by the bounds $s/2$ and $(2A+2)s$. From these endpoints choose an inclusion-maximal $s/R$-separated set. Its size is at most $N(s/R)-N(Rs)$ by adjoining the first set. Each chosen point accounts for only boundedly many pairs, because their centers are within $O_A(s)$ and are $4As$-separated. The differences telescope on $R$-power scales. The same proof on dyadic scales gives $O(|P|)$ pairs when their distances are in $[c2^t,C2^t]$ and every length-$2^t$ interval contains boundedly many first endpoints at scale $t$, counted with multiplicity. One uses radii $2^{t-h},2^{t+h}$ with $h$ fixed by $c,C$.

Thus the number of $(i,s)$ at scales $\ge s_0$ is at most $C_A M+k/\inf_{s\ge s_0} f(s)$, where $M$ counts the marks. For $K$ sufficiently large after $s_0$, each mark contributes at least $c_A\log(2+w_i)$ such scales. Also $M\log(2+K)$ is at most the sum on the left of (11). Choose $s_0$ to make the $k$ coefficient small, then increase $K$ to absorb the $M$ term. This proves (11).

Call $w_i\le K$ candidates. Each run has at most $2(K+1)$ such positions and at most two occurrences of each width. For a finite random starting point and fixed initial integer, let $h_i$ be the conditional entropy of the error given its past. In the past-dependent predictor distribute $(2+w_i)^{-2}$ uniformly over the $J$ possible nonzero errors, and put the remaining probability on zero. Its log loss is $2\log(2+w_i)+\log J$ at events and at most $2(2+w_i)^{-2}$ at zeros. Cross-entropy, (11), and the inverse-square sum on each run therefore give
$$
\sum_i\mathbb E[1_{w_i>K}h_i]\le\epsilon(\mathbb E k+1)
\tag{12}
$$
after increasing $K$. Pasts of mass zero have zero contribution.

#### Local entropy by superposition

From $z_i=\beta^{-1}z_{i+1}+e_i/b$ and geometric summation,
$$
\sum_{i=0}^m |z_i|\le C(k+1).
\tag{13}
$$
Let $T_\eta$ count residues $z_i$ within $\eta$ of a rounding boundary, including the final time. Fix the initial rounded value and a finite starting-point law, let $\bar k=\mathbb E k$, $0<\tau<1/4$, $l=\lfloor\tau m\rfloor$. Under (P), for any $\epsilon>0$ and all sufficiently large fixed $\nu$, with $\eta=\nu^{-2}$,
$$
H(e_0,\ldots,e_{m-1})
\le\mathbb EF_m+\epsilon(\bar k+1)+C\nu\mathbb ET_\eta+
 C_{\epsilon,\tau,\nu}+\sum_{j=m-l}^{m-1}\mathbb E h_j .
\tag{14}
$$

Take $M$ independent copies and independent uniform shifts $s\in\{0,\ldots,l\}$. Solve $u_s\equiv y_0\bmod a^m$ and $u_s\equiv0\bmod b^s$ by the Chinese remainder theorem. Using the start $\beta^{-s}(u_s+z_0)$ gives integer translates of the original trajectory from time $s$ onward. Before time $s$ its residues are $\beta^{j-s}z_0$ and its errors are zero. These padding residues stay at distance at least $(1-\beta^{-1})/3$ from the boundary and cost $O(1)$ by the quadratic upper bound at zero. Truncate each copy at time $m$. For two fixed nonnegative sequences, the expected sum of their aligned products is at most the product of their sums divided by $l+1$, since each pair of indices has alignment probability at most $1/(l+1)$. Apply this conditionally on the original trajectories, with the candidate sets and two-sided residue upper bounds fixed before sampling the shifts. For residues the extension at negative indices is the geometric padding from (13). Independence of the original copies gives a total pair bound
$$
V=C\frac{M(M-1)(\bar k+1)^2}{l+1}.
\tag{17}
$$

Let $Y$ be the coordinate sum of the shifted rounded trajectories. The summed errors and its known initial integer determine $Y$. At each position condition on all copy pasts, so next errors are independent and candidates are determined. Reveal the noncandidate errors. With at most one candidate, its error is recovered from the sum. With $q\ge2$ candidates the loss is bounded by $q\log(J+1)\le 2\binom q2\log(J+1)$. The chain rule, (12), and the pair estimate imply
$$
H(Y)\ge M[H(e)-\textstyle\sum_{m-l\le j<m}\mathbb E h_j
                  -\epsilon'(\bar k+1)]-O_K(V).
\tag{15}
$$
Here and in the corresponding upper bounds the entropies are conditional on shifts and averaged over them.

Let $W$ be the sum of shifted real starts and let $Z_j=\lfloor\beta^jW+\alpha\rfloor$. The possible $W$ lie in an interval of length $O(M)$ after fixing the shifts. Partition into half-open cells of width $\beta^{-m}$. The oscillation of $F_m$ per cell is bounded by $\|G'\|_\infty\sum_{j<m}\beta^{j-m}=O(1)$. Use Gibbs weights $\beta^m\int_{\rm cell}e^{-F_m}$: after covering the relevant cells by $O(M+1)$ intervals the weight sum is at most $O(M+1)e^{P_m}$. One cell contains at most $m+2$ different rounded words, since each coordinate changes monotonically by at most one and the sum of coordinate changes distinguishes the words. Thus $H(Z)\le \mathbb EF_m(W)+P_m+O(\log(m+2)+\log(M+2))$.

The bounded second derivative of $G$ implies
$$
G(\textstyle\sum_u z_u)\le\sum_uG(z_u)+\|G''\|_\infty\sum_{u<v}|z_uz_v|
$$
by integrating the mixed derivative in two variables and then iterating. Its error after averaging is $O(V)$. To bound $d_j=Z_j-Y_j$, take a largest residue in modulus and let $s'$ be the sum of the moduli of the rest. For $s'<\eta$ the rounding difference vanishes unless the largest residue is in the boundary layer, and then its modulus is at most one. Otherwise the pair sum controls the sum of moduli times $s'/2$, and a nonzero rounding difference is at most four times the sum of moduli. Padding incurs no boundary charge for the chosen $\eta$. Consequently $\mathbb E\sum|d_j|\le M\mathbb ET_\eta+8V/\eta$. The integer product weights proportional to $e^{-\nu|d_j|}$ give
$$
H(d)\le \nu M\mathbb ET_\eta+8\nu V/\eta+O((m+1)e^{-\nu}).
\tag{18}
$$
Since $Y=Z-d$, the upper bound from these estimates is $M\mathbb EF_m+O(M)+\nu M\mathbb ET_\eta+O((1+\nu/\eta)V)+O((m+1)e^{-\nu})+P_m+O(\log(m+2)+\log(M+2))$.

Choose $\epsilon'\le\epsilon/4$ first, fixing $K$. Take $\zeta=e^{-\nu/2}$ and $M=1+\lfloor\zeta m/(\bar k+1)\rfloor$. Divide the bounds by $M$. Pair losses have coefficient $O_K((1+\nu^3)\zeta/\tau)$ on $\bar k+1$, the integer-code normalization costs $O(e^{-\nu}/\zeta)(\bar k+1)$, and the growth and logarithmic losses are $o(1)(\bar k+1)/\zeta$ as $m\to\infty$ with $\nu$ fixed. Increase $\nu$, then $m$, to make these coefficients arbitrarily small. The finitely many short lengths are bounded by the finite alphabet. This proves (14).

#### Global entropy and summability

Partition the error indices by the right-end distances $d=n-j$ into dyadic intervals $[2^{u+v},2^{u+v+1})$ with a uniform phase $v\in[0,1)$. There are $O(\log(n+2))$ pieces. Condition at each start on the preceding errors and the initial integer, which fixes the local initial integer. A fixed position belongs to the last $\lfloor\tau m\rfloor$ points of its piece with probability at most $\log_2(1+2\tau)$: such a distance must satisfy $R\le d<(1+2\tau)R$ where $R$ is the piece's lower real endpoint. Indeed the first integer distance is $\lceil R\rceil$ and its offset from $R$ is less than one. There are at most $R+1$ integers in the piece, and if $R<1$ its tail is empty. Average or choose a phase with tail entropy at most this bound times the whole chain-rule entropy, plus an arbitrarily small slack. Piece endpoints charge the same residue at most twice.

Each event forces an adjacent residue of size at least $1/(a+b)$. On the residue interval, $\|z\|_{\mathbb R/\mathbb Z}\ge |z|/2$, so $k_n\le C(F_n+1)$. When $\alpha$ is uniformly chosen from $[1/3,2/3]$, a fixed orbit point has probability $O(\eta)$ of lying in the boundary layer, and can do so only when its distance from the integers is at least $1/3-\eta$. Thus there is a common $\alpha$ with $\mathbb E T_\eta\le C\eta(\mathbb EF_n+1)$ for the given finite law. The initial integer costs $O(1)$ on $[1,\beta]$, and the final rounded value determines $\lfloor\beta^nx\rfloor$ up to two choices. Sum (14), absorb the tail factor on the left, and choose $\tau,\epsilon$ small followed by $\nu$ large so that $\nu\eta=1/\nu$ is small. For any $\sigma>0$ this gives
$$
H(\lfloor\beta^nx\rfloor)\le(1+\sigma)\mathbb EF_n+C_\sigma\log(n+2).
\tag{20}
$$

In each occupied cell on $[1,\beta]$ choose a point $x_i$ within one of the infimum of $F_n$ and give it weight $e^{-(1+\sigma)F_n(x_i)}$. The exact Gibbs entropy identity and (20) bound the weight sum by $(n+2)^{C_\sigma}$. Each cell has length at most $\beta^{-n}$, so the scaled integral with exponent $1+\sigma$ satisfies the same bound up to a constant. By (10) and the quadratic lower bound, $\inf_x F_n(x)/\log(n+2)\to\infty$ on $[1,\beta]$. Taking $\sigma=\gamma/2$, the remaining factor $e^{-\gamma F_n/2}$ dominates every inverse polynomial. This proves (S). [OrbitSubspace.lean](RationalSelfSimilarMeasures/OrbitSubspace.lean) · [OrbitGlobalEntropy.lean](RationalSelfSimilarMeasures/OrbitGlobalEntropy.lean) · [PotentialSummation.lean](RationalSelfSimilarMeasures/PotentialSummation.lean)

### Application to the collision entropy

When $h_2>\chi$, the positive support has at least two digits. Integerize the positive digit differences and divide by their gcd, so their gcd is one. In these units let $w_0(t)=|\mathbb E e^{2\pi itD}|^2$, $w(t)=(1-\delta)w_0(t)+\delta$ for $0<\delta<1$, and $G=-\log w$. The mask is the characteristic function, in this convention, of a digit difference replaced by zero with probability $\delta$. The inequality $-\log w\ge1-w$ and the expression for $1-w$ as a positive combination of $2\sin^2(\pi dt)$ over integer differences $d$ prove the lower quadratic bound near the integers. The gcd condition forces positivity away from the integers. Compactness extends the bound to the entire period. The strictly positive mask also gives the requisite regularity.

Choose a gap $g$ with $b^{g+1}>2L$, where the infinite difference series is supported in $[-L,L]$. Choose $\ell$ large enough that $Q_\ell<r^{\ell+g}$. With $\delta=0$, the largest atom of an $\ell$-digit difference block is $Q_\ell$, by Cauchy–Schwarz applied to the prefix law and its translate, with equality at difference zero. All block masses are continuous in $\delta$ on a fixed finite set. For small positive $\delta$ the largest atom stays below $r^{\ell+g}$.

Keep $\ell$ masked digits and skip the next $g$, repeating with ratio $r^{\ell+g}$. Use the distinct aggregate values as the block alphabet. If the first differing block values cancel against later blocks, their difference $z/b^{\ell-1}$ divided by $r^{\ell+g}$ must lie in $\mathbb Z[1/b]$ and have modulus at most $2L$. Its value is $zb^{g+1}/a^{\ell+g}$, so $a^{\ell+g}$ divides the nonzero integer $z$, impossible by the strict gap bound. Distinct sums of $k$ blocks are therefore distinct rational numbers with denominators dividing $b^{(\ell+g)k}$, and their distances are bounded below by its reciprocal. Shmerkin gives a small-ball bound $C_\epsilon h^{1-\epsilon}$ uniformly in the center for each $0<\epsilon<1$, since the maximum atom is below the block ratio.

Let $W_m$ be the first $m$ masked digits of the thinned series, with characteristic function $\psi_m$. Inserting the skipped factors, all in $(0,1]$, gives $e^{-F_m(x)}\le\psi_m(\beta^{m-1}x)$. With $R=\beta^{m-1}$, majorize the frequency interval by a Gaussian centered at $Rv$. Nonnegativity of $\psi_m$, the Gaussian Fourier identity and the modulus-one phase give
$$
\beta^m\int_{v-2}^{v+2}e^{-F_m(x)}dx
\le C R\,\mathbb E e^{-\pi R^2 W_m^2}.
$$
The full thinned sum couples to $W_m$ within $Lr^m$ by using the same digits, including any incomplete final block. In shells $j\le R|W_m|<j+1$, the probability is at most $C_\epsilon((j+C)/R)^{1-\epsilon}$ by the small-ball bound, enlarged trivially for large radii. Summing against $e^{-\pi j^2}$ bounds the right side by $C'_\epsilon R^\epsilon$, uniformly in $v$. This is (P).

For $0\le z\le1$, weighted arithmetic-geometric mean gives $(1-\delta)z+\delta\ge z^{1-\delta}$. Put $\gamma=(1-\delta)^{-1}-1$. On the band $t=\beta^{n-1}x$ with $1\le x\le\beta$, independence and omission of Fourier factors of modulus at most one bound $|\widehat\mu(t)|^2$ by $e^{-(1+\gamma)F_n(x)}$, in the normalized frequency scale. Sum the band integrals using (S); bounded frequencies and reflection give the rest. Constant rescaling of frequency preserves $L^2$, and the finite-measure Fourier argument below supplies the density.

#### Fair binary digits

Clearing denominators and reducing modulo $b$ determines the last digit from the sum, and induction determines the entire word. Thus $Q_n=2^{-n}$ and for rational $1/2<r<1$ we have $h_2>\chi$. The collision-entropy criterion gives an $L^2$ density throughout that range, including $r=2/3$. [CollisionSufficiency.lean](RationalSelfSimilarMeasures/CollisionSufficiency.lean) · [BernoulliConvolution.lean](RationalSelfSimilarMeasures/BernoulliConvolution.lean)

### Information in exceptional windows

The collision-entropy argument is now complete. To use the weaker hypothesis $h>\chi$, we will condition on block types and bound the information carried by blocks with unusually large point masses. This requires the following extension of the rounded-orbit estimates.

For the rest of the orbit argument let $(x,\omega)$ have any finite joint law with $1\le x\le\beta$ and $\omega\in\{0,1\}^n$. Let $\pi$ be the Bernoulli law of parameter $0<p<1$, used as reference, and take $\alpha$ uniform and independent. Put
$$
K_n=1+\mathbb E\sum_{j<n}\|\beta^jx\|^2,\qquad
D_n=D(\mathcal L(\omega)\Vert\pi^n).
$$
Here $\|t\|$ denotes distance to the integers, and $l_i$ is the realized negative log conditional probability of $e_i$ given $\alpha,y_0,e_0,\ldots,e_{i-1}$ alone. Past fibres with zero mass contribute zero. Event-count, residue-sum, and rounding-boundary estimates from the previous proof hold with $K_n$ in place of the expected cost plus one. In particular, $\mathbb E\sum l_i\le CK_n$ by (12), the bounded alphabet, and the candidate count.

Given $\epsilon>0$, choose the candidate constant $K$ and then $B$ large and set $l_i^*=1_{w_i\le K}\min(l_i,B)$. The expected discarded information is at most $\epsilon K_n$ (39). For noncandidates this is (12). On candidate pasts each outcome contributes at most $e^{-B}$ to the expected excess over $B$, using $u e^{-u}\le1$ for $u\ge0$; multiply by the alphabet size and the expected candidate count. For fixed $x$, the union of candidate positions over all $\alpha$ still has size $O_K(1+\sum\|\beta^jx\|^2)$. Any possible event forces one adjacent point to be a fixed distance from an integer. Given the most recent possible event time, the beginning of a run has at most two possible integer values as $\alpha$ varies. Each gives only $2(K+1)$ candidate positions.

We need a bound on information in a window in terms of errors farther to its right. Fix the same $A$ as in (9), take $R=2^s$, and suppose $t+AR\le n$. At a candidate start $t$ construct a predictor for the next $AR$ errors from the past as follows.

1. Give each future tail symbol on $[t+R,t+AR)$ total nonzero mass $1/(AR)$ split over the alphabet and the rest to zero. A tail with $k'$ events costs $O(1+s k')$.
2. Given the tail, (9) determines $y_{t+R}$ modulo $a^{(A-1)R}$. Given $y_t$, the real start is in a unit rounding cell, so the possible $y_{t+R}$ lie in an interval of length $\beta^R+2$. The choice of $A$ gives at most two possibilities for sufficiently large $R$ (boundedly many at the remaining scales). Allocate equal shares to the candidates, allowing missing shares to be unused.
3. Each integer at $t+R$ restricts the start at $t$ to a cell of width $\beta^{-R}$. Enumerate the feasible head words in that cell using rational witnesses in the intersected half-open intervals, and allocate equal shares. The predictor for an error word sums over the middle integer choices that permit its head word. A nonempty intersection of the finitely many rounding cells is a half-open interval of positive width, so a real witness gives a rational one. The number is at most $1+O(Z_{t,s})$, where $Z_{t,s}$ counts times $0\le j<R$ with $\|\beta^{t+j}x+\alpha\|\le\beta^{j-R}$. Any boundary in the start cell must be that close to the realized point in its coordinate. Uniform averaging in $\alpha$ gives $\mathbb E_\alpha Z_{t,s}=O(1)$ by the geometric sum. The predictor itself depends on the specified past and the symbols it is encoding, without using the unknown $x$ to select its head alphabet.

For a true conditional law $q$ and a predictor of total mass at most one with weights $w$, $\mathbb E_q e^{\log(w/q)}\le1$. Thus the mean excess of $\log(w/q)$ over $3\log(s+1)$ is at most $(s+1)^{-3}$. Likewise the mean excess of $\log(1+O(Z_{t,s}))$ over that threshold under $\alpha$ averaging is $O((s+1)^{-3})$, by $(\log v-\lambda)_+\le ve^{-\lambda}$. For the first excess the candidate test is past-measurable. For the second use the union of candidate positions for fixed $x$ before averaging over $\alpha$. The full word surprisal dominates its head surprisal. Summing the excesses over candidate starts and scales proves, with nonnegative $U_{t,s}$,
$$
\sum_{j=t}^{t+R-1}l_j^*\le C s\,\#\{j\in[t+R,t+AR):e_j\ne0\}
                         +C\log(s+1)+U_{t,s},\qquad
\mathbb E\sum_{t,s}U_{t,s}\le C_KK_n .
\tag{40}
$$

Fix $p<d<1$ and $\delta>0$. Call a length-$L$ interval exceptional if it contains at least $dL$ ones. Let $M$ be the largest number of disjoint exceptional intervals each with truncated information at least $\delta L$. For every $\eta'>0$ and sufficiently large $L$ we claim
$$
L\mathbb EM\le \eta'K_n+C_d(D_n+1)+C_{\eta',d,\delta,K,B}\log(n+2),
\qquad C_d=D_{\rm bin}(d\Vert p)^{-1}.
\tag{42}
$$
The proof has four steps.

1. Choose a maximizing family and mark the first candidate in each interval. Each mark accounts for disjoint information at least $\delta L$ in the next $L$ positions including itself. For $R=2^s\ge64L$, call a scale empty at mark $i$ if $i+4AR\le n$ and there are no other marks in $[i+R/4,i+4AR]$. Let $m_i(s)$ count all marks within $R/32$ of $i$. At a fixed scale group the empty marks satisfying $\delta L m_i(s)\ge C_*\log(s+1)$ by taking the leftmost remaining center $i$ and collecting the relevant marks at distance at most $R/4$ to its right. Anchor the head window at the leftmost mark in $[i-R/32,i]$. The head includes both the assigned group information and the information from all $m_i(s)$ neighbors. It therefore contains at least $\delta L\max(|{\rm group}|,m_i(s))$. With $C_*=2C$, the logarithmic term in (40) uses at most half of this lower bound. The right windows of (40) have bounded multiplicity: successive centers at one scale are more than $4AR$ apart, and if two right windows intersect at scales whose ratio exceeds $16A$, the smaller center would be inside the larger one's empty range. The anchors at a fixed scale are distinct. Divide (40) by $s$ and sum, using the total excess bound. The result is
$$
\mathbb E\sum_{i}\sum_{\substack{s\ {\rm empty}\\\delta Lm_i(s)\ge C_*\log(s+1)}}L/s
\le C_{\delta,K}K_n .
\tag{43}
$$
2. Discard marks for which the inner sum of $1/s$ exceeds a fixed $J$; their expected number is $O(K_n/(JL))$. Continue to measure emptiness and neighbors in the original mark set. At a retained mark the neighbor threshold holds on all eligible scales $s\ge s_0=\lceil\log_2(64L)\rceil$. Otherwise a first failure $s$ has $s+1>\exp(\delta L/C_*)$. Fix $c_J=\exp(-2J-6)$. For sufficiently large $L$ the range $[c_Js,s/2]$ lies above $s_0$ and its reciprocal sum exceeds $J+1$. Before the first failure empty scales use at most $J$ of that sum. There are therefore $\gtrsim_J s$ nonempty scales there. Pick one other mark from the right window at each. Its distance is between $2^u/4$ and $4A2^u$ at scale $u$, so it can be reused only boundedly many times, and for large $s$ all the selected marks lie within $2^s/32$. Thus $m_i(s)\gtrsim_{A,J}s$, contradicting failure. The same reciprocal-sum argument supplies $\gtrsim_J s$ nonempty scales in $[c_J s,s/2]$ for all eligible $s\ge C_Js_0$.
3. Count dyadic cells meeting retained marks, summed over all scales up to the height of the tree. The small scales cost $O_J(M\log(L+2))$. For large exponents, group levels into $[s,2s)$ with $s$ doubling, and bound the cell count in a group by $s$ times the count at level $s$. Cells having retained marks only within $4A2^s$ of the endpoint cost $O_A(1)$ at level $s$, hence $O_A(\log(n+2))$ after weighting and summing. In any other cell choose an eligible representative. Its $\gtrsim_J s$ partners from the preceding step produce pairs at exponents $u\in[c_Js,s/2]$. At fixed $u$ only $O_J(1)$ doubling values of $s$ can occur. At each such $s$, representatives come one per $2^s$-cell, so every half-open interval of length $2^u$ contains at most two representatives. The dyadic packing bound following (11) counts all these pairs by $O_{A,J}(M)$ and therefore pays the weighted cell counts. To encode the retained family, traverse the fixed dyadic tree with two child-use flags per occupied internal cell, then write the offset of each recovered mark from its interval start in a fixed $\lceil\log_2(L+1)\rceil$-bit field. The decoder knows the height and then the number of offsets. This prefix-free code and Kraft's inequality give
$$
H(V_{\rm good})\le C_{A,J}(\mathbb E M\log(L+2)+\log(n+2)).
\tag{45}
$$
4. Under $\pi^n$, a fixed disjoint family of $M'$ length-$L$ intervals is all exceptional with probability at most $\exp(-L M'D_{\rm bin}(d\Vert p))$. Apply exponential Markov on each interval, with tilt $\log(d(1-p)/(p(1-d)))$, and use independence across intervals. Any probability supported on an event of reference mass $u$ has relative entropy at least $-\log u$ by log-sum. Apply this to the environmental law given $V_{\rm good}$ and average; its relative entropy is $D_n+I(\omega;V_{\rm good})\le D_n+H(V_{\rm good})$. Also $M\delta L\le\sum l_i^*\le B\,|\{\text{candidates}\}|$, hence $\mathbb EM=O_{K,B,\delta}(K_n/L)$. Increase $J$ to make the discarded fraction small and then $L$ to make $\log(L+2)/L$ small. This proves (42), with the coefficient of $D_n$ independent of $L$. [Section13Prediction.lean](RationalSelfSimilarMeasures/Section13Prediction.lean) · [Section13GoodMarks.lean](RationalSelfSimilarMeasures/Section13GoodMarks.lean) · [Section13ExceptionBound.lean](RationalSelfSimilarMeasures/Section13ExceptionBound.lean)

### The two-potential estimate

Let $G_0,G_1$ both be potentials as above and use the smaller quadratic lower bound. Let $0<d_0<\theta<1$, $0<p<d_0/8$, and put $F_w(x)=\sum_{j<n}G_{w_j}(\beta^jx)$ and $P_n(w)=\log^+\sup_v[\beta^n\int_{v-2}^{v+2}e^{-F_w(x)}dx]$. Hypothesis (P′) is that for each fixed $T\ge1$ and $\epsilon>0$, all sufficiently long concatenations of length-$T$ words having at most $\theta T$ ones each satisfy $P_n(w)\le\epsilon n$, where $n=kT$. The threshold is uniform over the word and interval center. For any $\sigma>0$ we will prove
$$
H(\lfloor\beta^nx\rfloor\mid\omega)
\le (1+\sigma)\mathbb EF_\omega(x)+C_\sigma(D_n+\log(n+2)).
\tag{47}
$$

#### Reduction to three local terms

For fixed $\alpha$, let $E$ be the error word. The final cell differs by at most a binary choice from the final rounded integer, which is determined by $(y_0,E)$. Bound the target by $O(1)+D_n$ plus the penalized entropy
$$
H(E,\omega\mid y_0,\alpha)+\mathbb E\log\pi^n(\omega).
\tag{50}
$$
On any consecutive partition, the chain rule and dropping past environments bound (50) by the sum of the block penalized entropies conditioned only on the error past. For a block this entropy is $H(E_I\mid\omega_I)-D(\mathcal L(\omega_I)\Vert\pi^{|I|})\le H(E_I)$ under that conditioning. This upper bound also lets us omit truncated pieces while charging their original error information.

Use the right-end dyadic partition from (20) for macro-intervals. Within each when conditioned on its start history, use $M=1+\lfloor\zeta m/(\bar k+1)\rfloor$ independent copies and the CRT shifts of length at most $\lfloor\tau m\rfloor$ from (14). Truncation at the right costs $O(\tau K_n)$ after averaging the dyadic phase. Further divide each shifted macro-interval into length-$L$ windows with a uniform offset modulo $L$. End pieces cost $O(L\log(n+2))$ after averaging. Use the actual environment and errors of each copy wherever present, including a window crossing its start. Divide the estimate by $M$ per macro-interval before averaging; denote summation and averaging with this factor by $\mathcal S$. In particular
$$
\mathcal S[m]\le C(K_n+\log(n+2))/\zeta .
\tag{52}
$$
We condition on each copy's error history up to the start of the window. Their remaining joint laws are independent under this conditioning.

In a complete window write $V$ for the vector of actual copy error words, $\Omega$ for their actual environments. At each position choose the first copy with a nonzero error somewhere in the following $R_0$ positions including the current one and staying inside the window, provided the copy is present at the current position. Call these copies eligible. Use its current bit, or an independent $\pi$ bit if no copy is eligible, to form the word $W$. Given $V$ the selector uses each input coordinate at most once, so this kernel sends the reference product for $\Omega$ to $\pi^L$. Data processing for the conditional relative entropies yields
$$
I(V;W)+D(\mathcal L(W)\Vert\pi^L)
\le I(V;\Omega)+D(\mathcal L(\Omega)\Vert\pi^{|\Omega|}).
$$
Consequently the input penalized entropy is at most $H(V\mid W)$. This is applied to actual coordinates only, with padding contributing deterministic errors.

The rounded coordinate sum $Y$ is a function of $V$ because its initial value is known under the history. Call a window bad when $W$ has more than $d_0L$ ones. For ordinary words condition on $W=w$ and then on $Y$. For bad words use the reference code given by the conditional law of $V$ before observing $W$. This bounds $H(V\mid W)$ by the sum of

1. $H(V\mid Y)$.
2. The ordinary part of $H(Y\mid W=w)$ averaged over $w$.
3. $\mathbb E[1_{\rm bad}\sum_{u,j}l_j^u]$ over actual copy positions. The reference law here factors by copy and time, so the cost is exactly the sum of the original surprisals conditioned on error pasts.

#### The loss in the three terms

For term 1 use the recovery argument of (15), with the original candidate sets restricted to the macro-interval. A zero run crossing its start still contributes at most $2(K+1)$ candidates. Condition on pasts to perform the entropy comparison, then remove the window conditioning before averaging shifts. The candidate sets are fixed before the shifts. Thus the total loss after division by $M$ and averaging is at most $\epsilon K_n+O_K(\zeta/\tau)(K_n+\log(n+2))$.

For term 2 let $Z$ round the summed real orbit and $d=Z-Y$. Use $H(Y\mid W=w)\le H(d\mid W=w)+H(Z\mid d,W=w)$. The fixed $d$ gives the rounded summed start, so the conditional real start lies in an interval of length one. The Gibbs cell bound in the proof of (14) now has error $P_L(w)+O(\log(L+2))$. Apply the integer-weight code (18) to the rounding differences and allow the conditioning and ordinary-word indicator to be dropped in the upper bounds on these nonnegative costs. The boundary accounting counts each endpoint at most twice. After averaging $\alpha$ the rounding loss is
$$
O(\nu^{-1}K_n)
+O((\nu^3\zeta/\tau+e^{-\nu}/\zeta)(K_n+\log(n+2))).
\tag{55}
$$
Here $\eta=\nu^{-2}$, the shift pairs use (17), and the time cost uses (52).

Expand the summed real cost using the mixed-derivative bound in (14), for each fixed chosen bit. Interactions cost $O(\zeta/\tau)(K_n+\log(n+2))$. For each true position and copy the original potential appears at most once, and discarding positions can only lower it. The extra cost when the chosen bit disagrees is $O(|z|^2)$ by the common quadratic upper bound. Eligible copies that lose to another copy are charged to pair overlaps of the original event-predecessor sets, of total sizes at most $R_0 k$ per copy. These give $O_{R_0}(\zeta/\tau)(K_n+\log(n+2))$. For an ineligible copy with $R_0$ positions fully available in the window the errors there vanish, so $|z_j|=\beta^{-R_0}|z_{j+R_0}|$. The remaining positions are within $R_0$ of the right edge and a fixed shifted position is in that edge with offset probability at most $R_0/L$. By (13) these cases cost
$$
O(\beta^{-R_0}+R_0/L)(K_n+\log(n+2)).
\tag{56}
$$
The initial CRT padding costs $O(1)$ per copy per macro-interval, which contributes only a logarithmic error after division. This leaves the original expected cost with coefficient exactly one, plus the ordinary-window $P_L$ and the cell cost. By (52) the latter is $O(\log(L+2)/(\zeta L))(K_n+\log(n+2))$.

For term 3 replace $l_j$ by $l_j^*$ at cost $\epsilon K_n$ by (39). Write $H_u^*$ for the information sum for copy $u$ in the window and $A_u$ for the number of its eligible positions. If the other copies together have at least $d_0L/4$ eligible positions, the contribution is bounded by $4\sum_{u\ne v}H_u^*A_v/(d_0L)$. Two original positions fall in the same window only if the post-shift distance is less than $L$, of probability at most $2L/(\lfloor\tau m\rfloor+1)$ for independent shifts. Use, before shifting, the original truncated information and original event-predecessor indicators as upper bounds. Their sums are $O_{K,B}(k+1)$ and $O_{R_0}(k+1)$. Thus after division and averaging the resulting coefficient is $O_{K,B,R_0,d_0}(\zeta/\tau)$ on $K_n+\log(n+2)$. The independent replacement word has probability exponentially small in $L$ of at least $d_0L/4$ ones by the Bernoulli deviation estimate ($p<d_0/8$); this case costs $O(e^{-cL}K_n)$.

Otherwise a bad window contributing for copy $u$ must take more than $d_0L/2$ ones from it. Its window either crosses the copy start, which costs at most $BL$ per copy per macro-interval, or corresponds to a full exceptional interval in the original word at threshold $d=d_0/4$. If $H_u^*<\delta L$, charge $H_u^*\le(2\delta/d_0)A_u$ and sum to get $O_{R_0,d_0}(\delta)(K_n+\log(n+2))$. If $H_u^*\ge\delta L$, each such window costs at most $BL$. The pulled-back windows are disjoint in each copy restricted to the original macro-interval. Averaging over the $M$ copies bounds their number by the expected maximum for the macro-interval under its conditioned original law. Undo this conditioning; the union of the maximum families over macro-intervals is disjoint in the original full word. Apply (42) to that full word once, after $\alpha$ averaging, to get
$$
B\eta'K_n+B C_d D_n+O_{\eta',d,\delta,K,B}(\log(n+2)).
\tag{57}
$$

#### Averaging the ordinary-window cost

Use a single auxiliary word $U$ for an entire shifted macro-interval. Use the same selection rule for bits with the following $R_0$ positions checked in the whole macro-interval and use the same independent fill bits. It is fixed independently of the window length and offset. On a complete window its restriction differs from $W$ at at most $R_0$ right-edge sites. Let $d_1=(d_0+\theta)/2$ and take $L$ large enough that $R_0/L\le d_1-d_0$. An ordinary window then has $U$-mean at most $d_1$.

For a word of length $m$, let $f_h(i)$ be the fraction of ones in its window of length $h$ starting at $i$, and $B_h(U)=\sum_i f_h(i)^2$ over complete windows. These sums lie in $[0,m]$. Fix $T\ge1$ and take $L$ a sufficiently large multiple, $k=L/T$. If a length-$L$ window has mean at most $d_1$, put $y_j=f_T(i+jT)$ and $\bar y=f_L(i)$. The fraction of its $T$-blocks with $y_j>\theta$ is at most $(k^{-1}\sum_j y_j^2-\bar y^2)/(\theta-d_1)^2$. Replace those blocks by zeros. By (P′) the replacement has $P_L\le \rho L$ for large enough $L$ with $T$ fixed. Each single bit change moves $P_L$ by at most $C_G=\|G_1-G_0\|_\infty$, by comparing the integrands and taking logarithms. For nonordinary windows the counted cost is zero and the variance term is nonnegative. Summing over all complete starts, each map $i\mapsto i+jT$ is injective into the starts of length-$T$ windows, yielding
$$
L^{-1}\sum_i 1_{f_L(i)\le d_1}P_L(U[i,i+L))
\le \rho m+C_*[B_T(U)-B_L(U)],
\quad C_*=\frac{C_G}{(\theta-d_1)^2}.
$$
Every complete start is selected by the offset with probability $1/L$. Replacing $U$ by the actual $W$ in the cost adds at most $C_G R_0m/L$. Choose lengths $L_1,\ldots,L_J$ successively, each a sufficiently large multiple of the preceding length, starting with $L_0=1$. Average the inequalities for those lengths with the same $U$. The square-sum differences telescope, bounding the expected ordinary-window cost by
$$
m(\rho+C_*/J+C_G R_0/L_1).
\tag{C}
$$

Combining (52), (55)–(57), term 1, (C), and the omitted pieces gives
$$
H(\lfloor\beta^n x\rfloor\mid\omega)
\le \mathbb EF_\omega+E_{\rm err}K_n+C_{\rm fix}(D_n+\log(n+2)).
$$
The coefficient $E_{\rm err}$ is bounded by a sum of constant multiples of
$$
\tau+\epsilon+\beta^{-R_0}+\nu^{-1}+\delta+B\eta'
+(1+\nu^3)\zeta/\tau+e^{-\nu}/\zeta+R_0/L_1+e^{-cL_1}
+\zeta^{-1}\big(\rho+C_*/J+C_G R_0/L_1+\log(L_1+2)/L_1\big).
$$
The coefficients of the first group depend only on the fixed model, except the light-window $\delta$ coefficient which may depend on $R_0,d_0$. The shift coefficient may depend on $K,B,R_0,d_0$. The remaining fixed losses and window-end constants enter $C_{\rm fix}$. In the outer averaging, use the phase estimate separately at each fixed $\alpha$, retaining the nonnegative boundary charges; then average the rounding layer using the common pointwise bound with $\eta=\nu^{-2}$. This costs $O(\nu\eta K_n)$. The maximum-family loss is from the entire word as in (57), without repeating the KL charge for each piece.

Take $\tau,\epsilon$ small first, fixing $K,B$, then $R_0$ large and $\delta,\eta'$ small. Choose $\nu$ large with $\zeta=e^{-\nu/2}$; only after that take $\rho$ small, $J$ large, and the successive lengths sufficiently large. This makes the coefficient arbitrarily small, uniformly in the finite input law and $n$. Since $K_n\le1+c^{-1}\mathbb EF_\omega$, this yields (47). This proof uses the finite-window variance estimate and telescoping in the lengths. [Section14NormalWindow.lean](RationalSelfSimilarMeasures/Section14NormalWindow.lean) · [Section14Reduction.lean](RationalSelfSimilarMeasures/Section14Reduction.lean) · [Section14Main.lean](RationalSelfSimilarMeasures/Section14Main.lean)

### Application to the Shannon entropy

#### Small moments of conditional Fourier integrals

Assume (47). For $\gamma>0$ let $Z_n(w)=\beta^n\int_1^\beta e^{-(1+\gamma)F_w(x)}dx$. As in the proof of (S), choose one nearly minimizing point per cell for each $w$, with weight $e^{-(1+\gamma)F_w}$, and let $Z'_n(w)$ be the sum of weights. Then $Z_n\le e^{1+\gamma}Z'_n$. Conditional on $w$, use the probabilities proportional to these weights. With environment law $\lambda$ the Gibbs identity and (47) at $\sigma=\gamma/2$ give
$$
\mathbb E_\lambda\log Z'_n
\le -(\gamma/2)\inf_{w,x}F_w(x)
+C_\sigma\big(D(\lambda\Vert\pi^n)+\log(n+2)\big).
$$
Now use $\lambda(w)$ proportional to $\pi^n(w)(Z'_n(w))^s$. The logarithm of the normalizing constant is $s\mathbb E_\lambda\log Z'_n-D(\lambda\Vert\pi^n)$. Choose one fixed $s\in(0,1)$ with $s C_\sigma<1$. By (10) and the common quadratic lower bound, $\inf_{w,x}F_w(x)/\log(n+2)\to\infty$ on the band $1\le x\le\beta$. The normalization bound is therefore summable after exponentiating:
$$
\sum_{n\ge1}\mathbb E_{\pi^n} Z_n(w)^s<\infty.
\tag{58}
$$

#### Block parameters and the two conditional masks

Suppose $h>\chi$. Remove zero-mass digits, clear denominators, translate a minimum digit to zero and divide by the gcd of the differences. These operations preserve $h$ and absolute continuity and give integral digits with differences of gcd one. There are at least two digits because a single digit gives $h=0$.

We use the following consequence of the finite-fibre bound. For $q>1$ let $H_{n,q}=-\log(\sum_s p_n(s)^q)/(q-1)$. If $m$ is fixed, each fibre of size at most $C$ has $(\sum q_i)^q$ between $\sum q_i^q$ and $C^{q-1}\sum q_i^q$ by the power inequality. Thus $H_{n,q}$ satisfies the same two inequalities as $H_n$ with loss $\log C$, and the rate $h_q$ is at least $(H_{m,q}-\log C)/m$. For fixed $m$, differentiating the finite power sum at $q=1$ gives $H_{m,q}\to H_m$. Given $c_0<h$, first take $m$ large and then $q>1$ close to one to get $h_q>c_0$. Markov's inequality applied to $p_n(S_n)^{q-1}$ then gives
$$
\mathbb P\{p_n(S_n)>e^{-c_0 n}\}
\le e^{(q-1)c_0 n}\sum_s p_n(s)^q
\le e^{-(q-1)(h_q-c_0)n}\longrightarrow0 .
\tag{33}
$$

Choose $\kappa>0$ with $4\kappa<h-\chi$, then $\theta>0$ with $(1-\theta)(\chi+\kappa)>\chi$, and choose $0<d_0<\theta$. Choose a fixed gap $g$ using the diameter of the difference series as in the collision proof. Keep $N$ digits out of every $N+g$ and put the remaining digits aside. The kept part and the omitted part are independent. The kept block score is $V=b^{N-1}\sum_{j<N}r^jD_j$ and its contraction is $R=r^{N+g}$. The added integerizing factor is a fixed scaling of the kept series. Set the bit to one if the middle $N-2$ digits have prefix-value mass greater than $e^{-(\chi+3\kappa)(N-2)}$. By (33) its probability $p$ tends to zero. The first and last digit are independent of this test. Convolution by the endpoint digits cannot increase a maximum mass, so the ordinary conditional law satisfies
$$
\max_v\mathbb P(V=v\mid\omega=0)
\le (1-p)^{-1}e^{-(\chi+3\kappa)(N-2)}
\le e^{-(\chi+2\kappa)(N+g)}.
\tag{59}
$$
Take $N$ large enough for this inequality and for $p<d_0/8$. If $p=0$, the gap argument proves injectivity of every word of distinct aggregate block values under the contraction $R$. Consequently its $k$-block collision probability is the $k$-th power of its one-block collision probability, which is at most the maximum atom in (59). The collision-entropy criterion at ratio $R$ applies.

If $p>0$, denote the two conditional characteristic functions in the $2\pi$ convention by $\phi_i(t)$ and use masks $w_i(t)=(1-\varepsilon_0)|\phi_i(t)|^2+\varepsilon_0$. The two conditional difference sets each have gcd one: varying the first digit with the rest fixed produces the original differences multiplied by $b^{N-1}$, and varying the last produces them multiplied by $a^{N-1}$. The original differences have gcd one and the powers are coprime. Therefore $G_i=-\log w_i$ meet all potential requirements by the sine-square argument. Their common quadratic bound uses the smaller constant. If $\Delta_i$ are the masked difference laws, Cauchy–Schwarz bounds the largest atom of the ordinary unmasked difference law by the largest ordinary atom. Choose sufficiently small positive $\varepsilon_0$ after fixing $N$ to get
$$
\|\Delta_0\|_\infty\le e^{-(\chi+\kappa)(N+g)} .
\tag{60}
$$

#### Growth for admissible environment words

A length-$T$ word $v$ is admissible if it has at most $\theta T$ ones. Let $\Delta_v^{(T)}$ be the law of $\sum_{j<T}R^j Z_j$ with independent $Z_j\sim\Delta_{v_j}$. The gap proof applies to any sequence of positive aggregate block scores from either difference alphabet after undoing the common integerization. It gives injectivity of the sum on such words, as well as a lower bound exponential in the length by clearing denominators. Hence
$$
\sup_v\|\Delta_v^{(T)}\|_\infty\le
e^{-(1-\theta)(\chi+\kappa)(N+g)T}<R^T .
\tag{61}
$$
The finite menu of these laws at ratio $s_0=R^T$ has uniform word separation for every length by the same denominator bound. If every atom is at most $c<s_0$, the $q$-power sum of word masses at strict stopping time $k_m$ is at most $c^{(q-1)k_m}$, since they sum to one. The stopping estimate proved from Shmerkin–Usuki below would, if the worst spectrum were less than $q-1$, bound it below by $(q-1)\log(1/c)/\log(1/s_0)>q-1$. Thus the worst spectrum is at least $q-1$ for all $q>1$. From the definition of its liminf, all sufficiently fine dyadic energies are at most $2^{-m(q-1-\epsilon)}$ uniformly in the menu sequence. Each cell mass is bounded by the $q$-th root of the energy. Taking $q$ large and covering an interval by a bounded number of comparable dyadic cells gives uniform small-ball bounds with any exponent $0<\alpha<1$.

Apply these bounds to the Gaussian argument used for (P), with the variable now written in base $\beta=R^{-1}$. An admissible finite concatenation, when read in reverse for the Fourier product, remains admissible block by block. Extend it with all-zero admissible blocks, couple the finite sum to the extended infinite series with a geometric tail, and use the uniform small-ball bounds. The factors $w_i$ are nonnegative, so the Gaussian majorant works uniformly in the interval center. For fixed $T$ this proves (P′).

#### Removing the conditioning

Let $\mu_\omega$ be the product-series law built from the conditional block laws for a fixed infinite environment. The mixture over $\pi^\mathbb N$ equals the kept law by independence on every cylinder and passage to the measurable sum. In each frequency band the weighted arithmetic-geometric mean used for the single mask gives
$$
\int_{\beta^{n-1}}^{\beta^n}|\widehat\mu_\omega(t)|^2dt
\le \beta^{-1}Z_n(\omega_{n-1}\cdots\omega_0),
\qquad
\gamma=(1-\varepsilon_0)^{-1}-1 .
$$
The reference finite environment law is invariant under reversal. By (58) and Tonelli, almost every environment has a finite sum of the $s$-powers of these band integrals. Since $s<1$, all sufficiently late integrals are at most one and each is bounded by its $s$-power. Thus $\widehat\mu_\omega\in L^2$ almost surely. The Fourier criterion gives $L^2$ densities for those laws. A Lebesgue-null Borel set has zero mass for almost every conditional law, hence for the mixture. Finally convolve with the independent omitted series and undo the fixed affine changes to recover absolute continuity of $\mu$. Along with strict necessity, pure type, and the integer-base case, this proves all the density and singularity criteria in the opening table. [Section15Normalize.lean](RationalSelfSimilarMeasures/Section15Normalize.lean) · [Section15Blocks.lean](RationalSelfSimilarMeasures/Section15Blocks.lean) · [Section15Growth.lean](RationalSelfSimilarMeasures/Section15Growth.lean) · [Section15Main.lean](RationalSelfSimilarMeasures/Section15Main.lean)

### Precise source inputs and their specialization

**Subspace theorem.** Use the following case of Evertse, Theorem 1.1. Take $n\ge2$ and the real place together with finitely many rational primes, and $n$ independent rational linear forms $L_{i,v}$ at each place. Given $C,\epsilon>0$, all primitive integer vectors satisfying
$$
\prod_v\prod_{i=1}^n |L_{i,v}(\mathbf X)|_v\le C\|\mathbf X\|_\infty^{-\epsilon}
$$
lie in a finite union of proper rational linear subspaces. Rational linear independence remains independence over each local field by the nonzero determinant. Each proper subspace lies in the kernel of a nonzero rational linear form, by extending a basis. This gives the finite list of relations used after (9). [SchlickeweiSource.lean](RationalSelfSimilarMeasures/SchlickeweiSource.lean)

**Homogeneous small-ball theorem.** Use Shmerkin v3, Definition 6.1 and the small-ball part of Theorem 6.2, for a finite rational digit law $p$, contraction $0<s<1$ and homogeneous series law $\xi$. Let $D_+$ be the positive support and $M_*=\max_d p(d)$. If for some $R>0$ and arbitrarily large $n$ every nonzero polynomial of degree at most $n$ with coefficients in $D_+-D_+$ satisfies $|P(s)|\ge s^{Rn}$, then for every $0<\alpha<\min(1,\log M_*/\log s)$,
$$
\xi((x-h,x+h))\le h^\alpha
$$
uniformly for $x$ and sufficiently small $h>0$. If distinct positive words of length $N$ have separation at least $c^N$ at arbitrarily large $N$, the coefficients of a nonzero polynomial of degree $\le N-1$ are the coordinate differences of two distinct such words. Using $n=N-1$ and $R=2\log c/\log s>0$ absorbs the difference of one in the exponent. Replacing $M_*$ by an upper bound $M$ only lowers the allowed exponent because $\log s<0$. For a closed radius-$h$ interval choose $\alpha'<\min(1,\log M/\log s)$ strictly above $\alpha$, apply the open-ball bound with radius $2h$, and use $(2h)^{\alpha'}\le h^\alpha$ for sufficiently small $h$. [ShmerkinSource.lean](RationalSelfSimilarMeasures/ShmerkinSource.lean)

**Markov stopped paths.** The input from Shmerkin–Usuki v1 is the conjunction of the spectrum limit (Lemma 4.4) and the subcritical conclusion of Corollary 5.5 and Theorem 6.1. The setting used here is a nonempty compact metrizable space with a Borel probability transition kernel of finite support at each state, bounded Borel real digits and fixed contraction $s\in(0,1)$. Code the path from state $x$ as $\sum_{j\ge0}s^j d(x_j)$, including $x_0=x$. Its law is $\mu_x$. At level $m$ stop at the first positive $k_m$ with $s^{k_m}<2^{-m}$ and let $P_x^{[m]}$ be the path law through time $k_m$. Let $E_m$ denote dyadic $q$-energy. For $q>1$ the limit $T=\lim_m-\log_2\sup_x E_m(\mu_x)/m$ exists. If $T<q-1$, assume (i) uniform finite endpoint-pair counts at every $m$ and eventually at most $e^{\epsilon m}$ for every $\epsilon>0$, and (ii) partitions of the positive stopped paths into finitely many classes, with the same subexponential bound on the class count, and separation at least $2^{-R_0m}$ within each class for a fixed $R_0>1$ and unbounded common scales $m$. The pairs in (i) record the stopped contraction and state. The conclusion is
$$
\liminf_m\inf_x
   \frac{-\log_2\sum_z P_x^{[m]}(\{z\})^q}{m}\le T,
$$
where the sum is over paths, before projecting to coded values. These assumptions are the one-dimensional fixed-ratio versions of those in the cited results.

To specialize, take the product of the one-sided full shift on a finite nonempty menu and the finite digit set, both with discrete factors. At $(\omega,d)$ draw $e$ from $\omega_0$ and move to $(\sigma\omega,e)$. This is a Borel kernel since all finite choices use the first menu coordinate. The finite prefix law is exactly the independent word law with deterministic menu coordinates, by multiplication of transition probabilities. Cylinder uniqueness gives the full independent orbit law. Its code is $d+sX_\omega$, where $X_\omega$ uses independent digit laws $\omega_0,\omega_1,\ldots$ starting at exponent zero. Every menu sequence occurs as an initial state.

For fixed $s$, each inverse image of a dyadic cell under $y\mapsto d+sy$ intersects at most $\lceil1/s\rceil+2$ original cells; the reverse intersection count is at most $\lceil s\rceil+2$. Each cell mass is a sum over the intersection cells. Raising a sum of at most $K$ terms to $q$ costs at most $K^{q-1}$ times the sum of the $q$-powers. Summing in the other direction and using $\sum a_i^q\le(\sum a_i)^q$ gives the uniform comparison both ways. Probability gives positive energy bounded by one. Taking the two suprema and applying $-\log_2/m$ changes the sequence by $O(1/m)$, so the original menu liminf equals $T$.

The stopped time is $k_m=\lfloor m/\log_2(1/s)\rfloor+1$. Its contraction and menu endpoint are fixed at the start, leaving at most the digit count possible endpoint pairs. Stopped path masses equal the corresponding products of the $k_m$ digit masses, so their energy is the desired word energy. If the positive words of length $N$ are separated by $c^N$, choose $m=\lfloor N\log_2(1/s)/2\rfloor$. At large $N$ this gives $k_m\le N$ and $N\le4m/\log_2(1/s)$. Append the same positive tail to both stopped words. Their initial-state-inclusive code difference is $s$ times their word-sum difference, so it is at least $s c^N\ge 2^{-R_0 m}$ for a fixed sufficiently large $R_0$. Take one class. Finally the infimum of the negative log energy over states is the negative log of the supremum of word energies, by positivity and continuity of the logarithm at the positive supremum. This yields the finite-menu estimate used after (61). [FixedRatioMarkov.lean](RationalSelfSimilarMeasures/FixedRatioMarkov.lean) · [DyadicAffineEnergy.lean](RationalSelfSimilarMeasures/DyadicAffineEnergy.lean) · [ShmerkinUsukiSource.lean](RationalSelfSimilarMeasures/ShmerkinUsukiSource.lean)

### The finite-measure Fourier argument

Let $\nu$ be a finite positive Borel measure with an $L^2$ characteristic function. Rescale frequency to the convention $\widehat\nu(\xi)=\int e^{-2\pi i\xi x}\,d\nu(x)$. Plancherel gives an $L^2(dx)$ inverse transform $g$. For any Schwartz test $\varphi$, Fubini gives $\int\mathcal F\varphi\,d\nu=\int\varphi\widehat\nu\,dx$, since $\nu$ is finite and $\varphi$ is integrable. Thus the Fourier transform of the distribution defined by $\nu$ equals the tempered distribution defined by the $L^2$ Fourier function. Inverting both distributions, using compatibility with the $L^2$ inverse transform, gives
$$
\int\psi\,d\nu
=\int \mathcal F^{-1}\psi(\xi)\widehat\nu(\xi)\,d\xi
=\int\psi(x)g(x)\,dx.
$$
For real tests take real parts and compare the locally integrable densities of these two real integrals under $\lambda=\nu+dx$. They are the Radon–Nikodym derivative of $\nu$ and $(\Re g)\,d(dx)/d\lambda$, respectively. Smooth compactly supported tests determine the locally finite signed measures, so the densities agree almost everywhere for $\lambda$. Consequently $\nu=(\Re g)_+\,dx$ by positivity of $\nu$ and the density identity, and $(\Re g)_+$ is in $L^2$ by domination by $|g|$. This is the finite-measure Fourier criterion proved using Mathlib. [FiniteMeasureFourier.lean](RationalSelfSimilarMeasures/FiniteMeasureFourier.lean)
