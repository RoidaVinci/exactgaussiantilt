module

public import GaussianTilts.BatchPilot
public import GaussianTilts.StepMixture

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace ShortStep
open Step
open Allocation (Operations Result queryCost)
variable {d m : ℕ} {n r C : ℝ} {f : Space d → ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {η : Measure U} {ν : Measure V}
  {p : Pilot.Randomized d (Space d × Space d) ℝ}
  {D : Local.Code (Space d) (Space d) d U V}
  {M : Space d → Operations (Space d) U V}

/-- A measurable and conditionally full set of tapes on which the procedure
returns the advertised report at the stated work or less. -/
structure Run {X T Y : Type} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y]
    (P : Program (Space d) (X × T) Y) (f : Space d → ℝ) (μ : Measure T)
    (g : X → T → Y) (c : X → T → ℕ) where
  ms : Measurable (Function.uncurry g)
  mw : Measurable (Function.uncurry c)
  ready : Set (X × T)
  mr : MeasurableSet ready
  full : ∀ x, ∀ᵐ t ∂μ, (x,t) ∈ ready
  runs : ∀ x t, (x,t) ∈ ready → P.RunsLE f (x,t) (g x t) (c x t)

end ShortStep
end GaussianTilts
