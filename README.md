# Rational self-similar measures in Lean 4

This repository formalizes the entropy criteria for Lebesgue densities of self-similar measures with a rational contraction ratio and finitely many rational digits.

- [Proof in English](PROOF.md) · [証明の日本語版](PROOF.ja.md)
- [Lean theorem statements](MainStatements.lean) · [Axiom reports](VerifyAxioms.lean)
- [Research notes](rational-self-similar-ac.md) · [Audit notes](rational-self-similar-ac-audit-ja.md) · [Formalization record](PROGRESS.md)

The two proof documents cover the results connected to the Lean development and identify the three explicitly assumed source theorems. The research and audit notes also discuss questions beyond that scope.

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
