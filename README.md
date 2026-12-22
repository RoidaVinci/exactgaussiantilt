# The Dimension-Free Query Complexity of Exact Gaussian Tilting

[Read the paper on arXiv](https://arxiv.org/pdf/2612.35381)

This Lean 4 formalization covers **30 of 31 numbered results, including all core theorems** and the sharp minimax query bounds for exact and approximate sampling. Theorems 2 and 21 and Lemma 23 use [explicit assumptions](RESULTS.md#mathematical-premises).

Formalization of [Theorem 17](RESULTS.md#theorem-17) (finite arithmetic, Appendix I.3) is in progress. None of the other 30 results depends on it.

## Checks

- Lean 4.37.1 checked **67 proofs** (30 numbered results and 37 supporting claims). All passed the [axiom audit](verification/axioms.txt) using only Lean's standard axioms.
- [Comparator](verification/appendix/report.json) independently checked two lower bounds in Appendix T.2. Comparison of the other 65 claims remains open.

[Results and assumptions](RESULTS.md) · [Verification guide](GUIDE.md) · [Check records](verification/README.md)
