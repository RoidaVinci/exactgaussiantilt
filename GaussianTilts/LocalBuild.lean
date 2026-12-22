module

public import GaussianTilts.LocalProgramReverse

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Lemma 10 (local Gaussian proposal). This packages one uniform pair of
adaptive programs. It applies to arbitrary latent probability spaces and
ordinary external parameters. The actual latent sampler, its oracle
implementation, and its uniform r-th moment are the inputs of the lemma. -/

open Allocation

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}

namespace Request
variable [Nonempty A] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  (D : Request oracle draw f ν μ l δ ξ r B)

def execution :
    Execution (Compile.code oracle draw δ) f D.model (forwardLaw d μ) (reverseLaw d μ) where
  measurableS := D.score_measurable
  measurableForwardWork := D.forwardWork_measurable
  measurableResult := D.result_measurable
  measurableReverseWork := D.reverseWork_measurable
  forwardReady := D.forwardReady
  reverseReady := D.reverseReady
  measurableForwardReady := D.forwardReady_measurable
  measurableReverseReady := D.reverseReady_measurable
  forwardFull := D.forward_full
  reverseFull := D.reverse_full
  forward := D.runs_forward
  reverse := D.runs_reverse

def outcome (hd : 0 < d) :
    Outcome (Compile.code oracle draw δ) f ν μ l δ r B where
  M := D.model
  execution := D.execution
  estimate x := Source.estimate hd (D.regular x) D.tolerance (D.exact x) D.order D.nonneg (D.cost x)
  mass_eq _ := rfl
  target_eq _ _ := rfl
  measurableState := D.state_measurable
  measurableScore := D.reverseScore_measurable
  measurableOK := D.reverseOK_measurable
  extra x := (D.source x).extra μ (l x) δ r
  measurableExtra := D.extra_measurable
  forward_bound x := (D.source x).forward_cost_point (D.regular x).measurable δ D.order (D.cost x)
  extra_bound x _ hq := Source.extra_bound hd (D.regular x) D.tolerance (D.exact x) D.order hq

end Request

/-- The code is independent of the scalar oracle, precision, latent law,
cost bound and requested moments. -/
theorem supports [Nonempty A] (hd : 0 < d) :
    Supports (Compile.code oracle draw δ) oracle draw δ := by
  intro ν μ _ _ f l ξ r B D
  exact ⟨D.outcome hd⟩

/-- Lemma 10, ready for composition with the allocation and path programs. -/
theorem build [Nonempty A] (hd : 0 < d) : Compiler A X d β T := by
  intro δ oracle draw
  exact ⟨Compile.code oracle draw δ, supports hd⟩

end GaussianTilts.Local
