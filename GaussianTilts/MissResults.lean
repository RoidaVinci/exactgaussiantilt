module

public import GaussianTilts.MissAsymptotic
public import GaussianTilts.MissNumeric
public import GaussianTilts.MissOrthant
public import GaussianTilts.MissPrecision

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper

open Miss

/-- Asymptotic leading lower constant for arbitrary adaptive samplers. -/
theorem leadingConstant : LeadingClaim :=
  ⟨fun _ hε _ => leading_real hε,numeric_four,leading_four⟩

/-- Rounding the target leaves the leading lower bound unchanged, even if
the zero value is promised and the algorithm may query at real points. -/
theorem roundedCost : RoundedCostClaim :=
  ⟨nearest_exists,fun _ hε _ => leading_rounded hε⟩

end GaussianTilts.Paper
