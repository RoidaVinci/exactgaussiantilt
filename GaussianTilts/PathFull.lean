module

public import GaussianTilts.RecordPair
public import GaussianTilts.PathSegment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Path
variable {d : ℕ} {B ξ r s t a L C : ℝ}

/-- The reference state stores the complete sequence of Gaussian increments.
The conditional forward procedure may reuse those increments. Only endpoint
evaluation will require an oracle query in the target program. -/
def Full (d : ℕ) (B ξ r L C : ℝ) : Prop :=
  ∃ (Z U V : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
    (_ : Inhabited Z) (_ : StandardBorelSpace Z) (_ : StandardBorelSpace U)
    (_ : StandardBorelSpace V) (P : Measure Z) (μ : Measure U) (ν : Measure V)
    (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (e : Z → Space d) (D : ScoreRoutines (Space d) Z U V),
    MeasurePreserving e P (gaussian d) ∧
    ∀ (f : Space d → ℝ), IsObserved B ξ f →
      ∃ M : Operations Z U V, D.Exec f M P μ ν ∧ M.ReverseLaw P μ ν ∧
        M.K ≤ Real.exp L ∧
        (∀ z, Integrable (fun t => Real.log (M.S z t)) μ ∧
          f (e z) - logZ f - L ≤ ∫ t, Real.log (M.S z t) ∂μ) ∧
        queryCost ν M.reverseWork r ≤ ENNReal.ofReal C ∧
        M.weightedForward P μ r ≤ ENNReal.ofReal (Real.exp L * C)

end Path
end GaussianTilts
