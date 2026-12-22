module

public import GaussianTilts.FixedSpec
public import GaussianTilts.GrowingSpec
public import GaussianTilts.ProbeWitnessSpec

public section

/-! The Dimension-Free Query Complexity of Exact Gaussian Tilting

Consequences in Sections 1.1, B and T.2 and the first Gaussian block of Theorem 2. -/

namespace GaussianTilts.Certificate
open GaussianTilts.Paper

/-- Section 1.1 and Appendix B, pp. 2 and 11. Sharp order in dimension d. -/
theorem dimensionOrder : DimensionOrderClaim := by sorry

/-- Section 1.1, p. 2. The boundary for a linear expected budget is c = 8. -/
theorem linearBudget : LinearBudgetClaim := by sorry

/-- Appendix T.2, p. 52. Strict lower tail for exact sampling. -/
theorem growingTail : GrowingTailClaim := by sorry

/-- Appendix T.2, p. 52. Minimax lower bound up to real order exp(L²/2). -/
theorem growingMoment : GrowingMomentClaim := by sorry

/-- Theorem 2, p. 2 and Appendices K and N. Gaussian first block at every level for the sampler of mean cost at most 162.72. -/
theorem gaussianFirstBlock : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Caffarelli → Balanced.Gross → Balanced.Wrapper.GaussianProbeClaim := by sorry

end GaussianTilts.Certificate
