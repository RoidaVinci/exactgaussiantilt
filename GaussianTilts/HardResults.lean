module

public import GaussianTilts.HardResponse

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- Deterministic cap lower bound on the smooth bounded family. -/
theorem theorem24 : ProjectionLower :=
  projected bias_pos family_mass (fun _ _ hx => family_regular hx)

/-- Worst-case strict tail for every sampler exact on that family. -/
theorem corollary25 : ExactTailLower := tail_of_lower theorem24

theorem cap_lower : LowerCap := cap_of_lower theorem24

end GaussianTilts.Paper.Hard
