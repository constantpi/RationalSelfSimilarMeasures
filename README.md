# Rational self-similar measures in Lean 4

This repository formalizes the entropy criteria for Lebesgue densities of self-similar measures with a rational contraction ratio and finitely many rational digits.

- [Proof in English](PROOF.md) · [証明の日本語版](PROOF.ja.md)
- [Lean theorem statements](MainStatements.lean) · [Axiom reports](VerifyAxioms.lean)

Each proof document gives an overview followed by a self-contained account of the formalized arguments. The detailed proof states the three external source theorems and derives the forms used in Lean.

## Where to start in Lean

### The random series and its law

In [Model.lean](RationalSelfSimilarMeasures/Model.lean#L47), three definitions construct the model for a noninteger base:

- [System.scoreMeasure](RationalSelfSimilarMeasures/Model.lean#L47) is the independent product measure for the digit sequence with common law S.weights.
- [System.randomSum](RationalSelfSimilarMeasures/Model.lean#L51) maps a sequence d to $\sum_{j\ge0} r^j d_j$.
- [System.law](RationalSelfSimilarMeasures/Model.lean#L70) pushes the product measure forward by System.randomSum. It is the distribution of the series.

[RationalSystem.scoreMeasure](RationalSelfSimilarMeasures/RationalSystem.lean#L61), [RationalSystem.randomSum](RationalSelfSimilarMeasures/RationalSystem.lean#L69), and [RationalSystem.law](RationalSelfSimilarMeasures/RationalSystem.lean#L88) give the same construction for all rational contractions $0<r=a/b<1$, including $a=1$.

### Main theorems

- [entropyDensityEquivalence_of_sources](RationalSelfSimilarMeasures/SourceTheorems.lean#L58) gives the noninteger-base criterion $h>\chi$ if and only if the law has a probability density, where $\chi=\log(b/a)$.
- [rational_hasDensity_iff_of_sources](RationalSelfSimilarMeasures/SourceTheorems.lean#L98) gives the full rational criterion. A density exists exactly when $a=1$ and $h=\chi$, or $a>1$ and $h>\chi$. The external assumptions and conclusion are also visible in its [type check](MainStatements.lean#L381).
- [collisionEntropySufficiency_of_sources](RationalSelfSimilarMeasures/SourceTheorems.lean#L16) gives an $L^2$ density for a noninteger base when $h_2>\chi$.

### The fair Bernoulli convolution at $r=2/3$

[bernoulliConvolution](RationalSelfSimilarMeasures/BernoulliConvolution.lean#L51) defines the law for fair digits $0$ and $1$, and [bernoulliTwoThirds](RationalSelfSimilarMeasures/BernoulliConvolution.lean#L56) sets $r=2/3$. The public theorem [bernoulli_two_thirds_L2_of_sources](RationalSelfSimilarMeasures/SourceTheorems.lean#L38) gives an $L^2$ density with the Schlickewei and Shmerkin results as explicit inputs.

To follow the Lean proof, start at [bernoulli_two_thirds_L2](RationalSelfSimilarMeasures/BernoulliConvolution.lean#L374), which applies the general fair rational-parameter result. The key finite-word steps are [fairBernoulliSystem_prefixSum_injective](RationalSelfSimilarMeasures/BernoulliConvolution.lean#L135) and [fairBernoulliSystem_collisionProbability](RationalSelfSimilarMeasures/BernoulliConvolution.lean#L266). They give $Q_n=2^{-n}$ and hence $h_2=\log 2>\log(3/2)$.

## AI Disclosure

This project originated from a mathematical question posed by Hikaru Wada about infinite sums of independent random variables. The subsequent problem formulation, mathematical proof discovery, Lean 4 formalization, and documentation were carried out primarily using AI systems, including GPT-6.3 Astra.

This repository is an experiment in AI-assisted mathematical research and formal verification.

## Research Status

The formalized proofs are checked by Lean 4 and Mathlib. Some of the main results depend on explicitly stated external mathematical theorems whose proofs have not yet been formalized in this repository.

The results have not undergone independent mathematical peer review, and their novelty has not been fully established. The original question of decidability of absolute continuity remains open in this project.

Independent verification, corrections, and contributions are welcome.

## Related Work

For the special case of the Bernoulli convolution at $r=2/3$, see also Rahil Banthia's [The Bernoulli convolution at two thirds has a square-integrable density](https://delphi.science/r/palomar/PALOMAR-2026-12-14-000027), registered in December 2026.

## Verification

With Elan installed, the pinned Lean toolchain is selected from the repository root. Run the same checks as GitHub Actions on Linux.

~~~sh
lake exe cache get
lake build
bash check-imports.sh
bash check-axioms.sh
bash check-main-theorem.sh
~~~

The import check follows Lean's parsed imports from the library entry point and requires every library source to be reachable. The axiom check inspects every compiled library declaration, allowing only the three standard axioms listed in the script, and rejects unfinished-proof diagnostics. The last script checks the public theorem types in MainStatements.lean and runs the reports in VerifyAxioms.lean.

## License

This project is licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) for details.
