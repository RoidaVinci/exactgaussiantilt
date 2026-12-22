# Verification record

Lean 4.37.1 built the primary solution from the annotated sources with cached dependencies. The supplementary solutions reused those project modules. The three audit files produced the combined [axiom listing](axioms.txt).

The separate [Appendix T.2 check](appendix/README.md) covers `growingTail` and `growingMoment`. The [report](appendix/report.json) records acceptance by Comparator and Lean’s default kernel for these two declarations. The challenge and solution files for that check are in their own directory. The libraries they import are identical to those in this distribution.

The complete set of 67 declarations has build and axiom checks. The only Comparator verdict included here covers the two declarations above.

All 67 target declarations use only `propext`, `Classical.choice` and `Quot.sound` as logical axioms. See the [assumption table](../RESULTS.md#mathematical-premises) for the mathematical premises of the ten conditional implications.

The `unit`, `bounds` and `sampling` configurations contain 20, 15 and 26 distinct targets respectively. Their disjoint union equals the target list in [comparator.json](../comparator.json). The [supplementary configuration](consequences.json) adds five distinct targets and the [transcript configuration](trace.json) adds one.
