module

public import GaussianTilts.LatencyProofSearch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

open Latency

/-- Proposition 26. Coarse and fine search with paid scalar replies, and
a reverse proposal producing the exact successful part of the tilted pair. -/
theorem proposition26 : SearchClaim := by
  refine ⟨1100000000,Latency.rate,Latency.speed,100000000000000000,by decide,Latency.rate_pos,Latency.speed_pos,
    by norm_num,fun B hB L hL d _ => ⟨search d L B,fun f hf => ⟨?_⟩⟩⟩
  exact {
    Y := Y L f
    R := R L B f
    work := Latency.work d
    hmY := Y_m hL hf
    hmR := R_m hL hf B
    hmW := work_m d
    full := fun _ hz => search_front hL hf hB hz
    test := fun _ hz => search_test hL hf hB hz
    failure := fun _ hz => failure hL hf hB hz
    mass := account (Y_m hL hf)
    levels := search_levels hL hf hB
    reverse := spent hL hf hB
    accepted := fun _ hT => search_law hL hf B hT
    cost := charge_moment d }

end GaussianTilts.Paper
