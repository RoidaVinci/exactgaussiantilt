module

public import GaussianTilts.GrowingMoment

public section

/-! The Dimension-Free Query Complexity of Exact Gaussian Tilting

Appendix T.2, p. 52. Consequences for exact sampling. -/

namespace GaussianTilts.Certificate
open GaussianTilts.Paper

/-- Strict lower tail for the query count of exact samplers. -/
theorem growingTail : GrowingTailClaim := GaussianTilts.Paper.growingTail

/-- Minimax bound for real moment orders up to exp(L²/2). -/
theorem growingMoment : GrowingMomentClaim := GaussianTilts.Paper.growingMoment

end GaussianTilts.Certificate
