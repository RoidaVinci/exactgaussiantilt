module

public import GaussianTilts.FixedDimension
public import GaussianTilts.GrowingMoment
public import GaussianTilts.ProbeWitness

public section

/-! The Dimension-Free Query Complexity of Exact Gaussian Tilting

Consequences in Sections 1.1, B and T.2 and the first Gaussian block of Theorem 2. -/

namespace GaussianTilts.Certificate
open GaussianTilts.Paper

/-- Section 1.1 and Appendix B, pp. 2 and 11. Sharp order in dimension d. -/
theorem dimensionOrder : DimensionOrderClaim := GaussianTilts.Paper.dimensionOrder

/-- Section 1.1, p. 2. The boundary for a linear expected budget is c = 8. -/
theorem linearBudget : LinearBudgetClaim := GaussianTilts.Paper.linearBudget

/-- Appendix T.2, p. 52. Strict lower tail for exact sampling. -/
theorem growingTail : GrowingTailClaim := GaussianTilts.Paper.growingTail

/-- Appendix T.2, p. 52. Minimax lower bound up to real order exp(L²/2). -/
theorem growingMoment : GrowingMomentClaim := GaussianTilts.Paper.growingMoment

/-- Theorem 2, p. 2 and Appendices K and N. Gaussian first block at every level for the sampler of mean cost at most 162.72. -/
theorem gaussianFirstBlock : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Caffarelli → Balanced.Gross → Balanced.Wrapper.GaussianProbeClaim := GaussianTilts.Paper.Balanced.Wrapper.gaussian_probes

end GaussianTilts.Certificate
