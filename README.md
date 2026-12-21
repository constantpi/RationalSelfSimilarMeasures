# Rational self-similar measures in Lean 4

This repository formalizes the entropy criteria for Lebesgue densities of self-similar measures with a rational contraction ratio and finitely many rational digits.

- [Proof in English](PROOF.md) · [証明の日本語版](PROOF.ja.md)
- [Lean theorem statements](MainStatements.lean) · [Axiom reports](VerifyAxioms.lean)

Each proof document gives an overview followed by a self-contained account of the formalized arguments. The detailed proof states the three external source theorems and derives the forms used in Lean.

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
