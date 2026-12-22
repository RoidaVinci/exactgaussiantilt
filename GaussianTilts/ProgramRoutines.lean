module

public import GaussianTilts.ProgramBorel
public import GaussianTilts.AllocProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! Computational hypotheses of the allocation lemma. These are programs
for the primitives only, before insertion, redrawing, acceptance or restart.
The forward score and the score reported on reverse success are unnormalized. -/

namespace Allocation

/-- A tagged reverse report. Failure does not have to reveal a default state. -/
abbrev Result (Z : Type*) := Unit ⊕ (Z × ℝ)

structure Routines (A Z F R : Type*) [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace F] [MeasurableSpace R] where
  forward : Program A (Z × F) ℝ
  reverse : Program A R (Result Z)
  target : Program A Z ℝ

variable {A Z F R : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  [MeasurableSpace F] [MeasurableSpace R]

open Classical in
def Operations.result (M : Operations Z F R) (w : R) : Result Z :=
  if w ∈ M.ok then .inr (M.exposed w) else .inl ()

theorem Operations.result_measurable (M : Operations Z F R) : Measurable M.result :=
  Measurable.ite M.measurableOK (measurable_inr.comp M.measurableExposed) measurable_const

/-- Forward correctness is required conditionally at almost every state.
The work bound includes all queries used to return the score. -/
structure Routines.Implements (D : Routines A Z F R) (f : A → ℝ)
    (M : Operations Z F R) (P : Measure Z) (μ : Measure F) (ν : Measure R) : Prop where
  forward : ∀ᵐ z ∂P, ∀ᵐ u ∂μ, D.forward.RunsLE f (z,u) (M.S z u) (M.forwardWork z u)
  reverse : ∀ᵐ w ∂ν, D.reverse.RunsLE f w (M.result w) (M.reverseWork w)
  target : ∀ᵐ z ∂P, D.target.RunsLE f z (M.T z) 2

end Allocation

end GaussianTilts
