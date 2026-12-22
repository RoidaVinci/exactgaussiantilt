# Formal statements and verification

This guide accompanies *The Dimension-Free Query Complexity of Exact Gaussian Tilting* by Roi Vence-Nogueira, December 21, 2026.
The page numbers below refer to the 54-page paper with SHA-256 digest
`660c72ff542e64c08f8169172ea5fb25c65ec276b7bf0432b88e1376b81d7a42`.

The main minimax result, `theorem1`, proves the sharp query order for exact sampling and for every fixed total variation tolerance below one. It also gives the logarithmic limit 1/8. Its proof uses no additional mathematical assumptions.

## Scope

The [results index](RESULTS.md) lists all 31 numbered results, including the open case, and links each formal claim to its statement. Three challenges select 67 propositions.

| Selected propositions | No external mathematical premises | With explicit literature premises | Total |
| --- | ---: | ---: | ---: |
| Numbered results | 27 | 3 | 30 |
| Supporting results | 30 | 7 | 37 |
| Total | 57 | 10 | 67 |

Two qualifications matter for interpreting this count.

* **Theorem 2, page 2.** Under four stated inequalities a single exact sampler has a uniform mean of at most 162.72 queries and a finite uniform second moment. The specification bounds the perturbation scale at every level. `gaussianFirstBlock` specifies the joint law when the run begins with a column query. `gaussianTrace` records the Gaussian sources and the sequence of all paid requests, including later adaptive blocks and rejected trials. The proof uses a different allocation schedule from the paper's numerical table. See [the numerical certificate](RESULTS.md#theorem-2).
* **Theorem 17, Appendix I.3, pages 25–28.** The finite interface and the orientation subroutine have proofs. A proof of the full internal bit complexity remains open in Lean. The challenges exclude this claim. See [the finite arithmetic bounds](RESULTS.md#theorem-17).

Theorem 2, Theorem 21 and Lemma 23 account for the three conditional numbered results. The [assumption table](RESULTS.md#mathematical-premises) identifies all ten conditional statements, including the proximal sampling results from Section 1.3 and Appendix V. Mathematical hypotheses appear in the theorem types. No literature result has been installed as a Lean axiom.

## Reading the formalization

1. Read [Challenge.lean](Challenge.lean) for the 61 primary claims, [ConsequencesChallenge.lean](GaussianTilts/ConsequencesChallenge.lean) for [five additional claims](RESULTS.md#further-consequences) and [TraceChallenge.lean](GaussianTilts/TraceChallenge.lean) for the complete sequence of queries in Theorem 2. These files specify the statements for Comparator independently of the proofs. Each declaration includes a reference to the paper.
2. Review [Statements.lean](GaussianTilts/Statements.lean) for the scalar oracle, cost, error and sampling definitions, then [Additional.lean](GaussianTilts/Additional.lean) for the remaining propositions and mathematical premises. These specifications import only Mathlib and, for the second file, the first specification.
3. The supplementary specifications are [FixedSpec.lean](GaussianTilts/FixedSpec.lean), [GrowingSpec.lean](GaussianTilts/GrowingSpec.lean) and [ProbeWitnessSpec.lean](GaussianTilts/ProbeWitnessSpec.lean). They depend only on the specifications above.
4. [ProbeTraceSpecTape.lean](GaussianTilts/ProbeTraceSpecTape.lean) specifies the independent trial inputs. [ProbeTraceSpec.lean](GaussianTilts/ProbeTraceSpec.lean) constructs the ordered requests from these inputs.
5. [Solution.lean](Solution.lean), [ConsequencesSolution.lean](GaussianTilts/ConsequencesSolution.lean) and [TraceSolution.lean](GaussianTilts/TraceSolution.lean) connect the claims to their proofs. No solution imports a challenge.

## Verification

For the recorded results, see the [verification record](verification/README.md). Rebuilding the project and checking proof exports can require substantial memory. Run comparisons one at a time on a machine with sufficient resources.

[comparator.json](comparator.json) selects 61 claims, [consequences.json](verification/consequences.json) selects five more and [trace.json](verification/trace.json) selects the transcript claim. All configurations permit `propext`, `Classical.choice` and `Quot.sound` and allow no definition holes. The [axiom listing](verification/axioms.txt) reports each proof's logical dependencies. A mathematical assumption written to the left of an implication is a hypothesis and will not appear in that listing.

The project pins Lean 4.37.1 and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. For an independent check, review the challenge, its imports, the Lake configuration and the pinned dependencies. Use a fresh extraction with no `.lake` directory on Linux as an unprivileged user. Dependency resolution requires Git and network access. Sandboxing requires Bubblewrap and enabled user namespaces.

```sh
sha256sum --check --quiet SHA256SUMS
lake comparator --paranoid --json > comparison.json
lake env lean Audit.lean
```

Check the supplementary claims in a separate fresh extraction.

```sh
sha256sum --check --quiet SHA256SUMS
lake comparator --config verification/consequences.json --paranoid --json > consequences-report.json
lake env lean AuditConsequences.lean
```

Check the transcript in a third fresh extraction.

```sh
sha256sum --check --quiet SHA256SUMS
lake comparator --config verification/trace.json --paranoid --json > trace-report.json
lake env lean AuditTrace.lean
```

`--paranoid` requests Lean's default kernel and the five additional bundled checkers. Omit the flag to use the default kernel alone. The three configurations below partition the 61 primary claims for smaller comparisons. Run each in its own fresh extraction to give each comparison a clean build directory.

```sh
lake comparator --config verification/unit.json --json > unit-report.json
lake comparator --config verification/bounds.json --json > bounds-report.json
lake comparator --config verification/sampling.json --json > sampling-report.json
```

For compilation alone use `lake build Solution GaussianTilts.ConsequencesSolution GaussianTilts.TraceSolution`. Comparator checks agreement with the formal challenge, permitted axioms and acceptance by the selected kernels. The correspondence between the formal definitions and the paper requires mathematical review. The command `lake comparator --help` describes the trust assumptions in detail.
