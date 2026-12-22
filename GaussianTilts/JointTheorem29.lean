module

public import GaussianTilts.JointUpper
public import GaussianTilts.LatencyUnit
public import GaussianTilts.MissJointResults

@[expose] public section

namespace GaussianTilts.Paper

/-- The dimension-uniform deterministic budget in the joint regime.
The upper bound uses the exact unit sampler inside each proximal step. -/
theorem theorem29 : JointClaim :=
  ⟨Joint.upper Latency.unit_tail,jointLower⟩

end GaussianTilts.Paper
