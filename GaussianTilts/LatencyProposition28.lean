module

public import GaussianTilts.LatencyUseSearch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

/-- Proposition 28. The hierarchy of independent bounded corrections
has exact reciprocal mean and an integrated exponential work bound. -/
theorem proposition28 : CorrectionClaim := by
  intro K a hK ha
  refine ⟨Latency.Bounded.threshold a,Latency.Bounded.pace K a,40,
    Latency.Bounded.threshold_pos ha,Latency.Bounded.pace_pos hK ha,by norm_num,?_⟩
  intro B hB L hL d _ S
  exact ⟨Latency.Bounded.corrector S,fun _ hf _ D =>
    Latency.Bounded.complete hL hf D hK ha hB⟩

end GaussianTilts.Paper
