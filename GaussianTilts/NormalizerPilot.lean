module

public import GaussianTilts.NormalizerDifference
public import GaussianTilts.ProgramAllocation
public import GaussianTilts.PilotTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Each cell uses four independent public pilot estimators. Form their
signed difference first and then clip to the unit interval. -/

abbrev Arm := Bool × Bool
abbrev Seeds := Arm → ℝ
abbrev seedsLaw : Measure Seeds := Measure.pi (fun _ : Arm => seedLaw)

def clip (x : ℝ) : unitInterval :=
  ⟨min 1 (max 0 x),le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_measurable : Measurable clip :=
  (measurable_const.min (measurable_const.max measurable_id)).subtype_mk

def combine (u : Arm → ℝ) :=
  clip (u (false,false) + u (false,true) - u (true,false) - u (true,true))

theorem combine_measurable : Measurable combine :=
  clip_measurable.comp ((((measurable_pi_apply (false,false)).add
    (measurable_pi_apply (false,true))).sub (measurable_pi_apply (true,false))).sub
      (measurable_pi_apply (true,true)))

def stage (k : ℕ) (a : Arm) := if a.1 then k+1 else k

def factor (B : ℝ) (k : ℕ) (a : Arm) :=
  if a.2 then -beta B (stage k a) else beta B (stage k a)

theorem factor_abs (B : ℝ) (k : ℕ) (a : Arm) :
    |factor B k a| = beta B (stage k a) := by
  unfold factor
  split <;> simp [abs_of_nonneg (beta_nonneg B (stage k a))]

theorem le_stage (k : ℕ) (a : Arm) : k ≤ stage k a := by
  unfold stage
  split <;> omega

variable {d : ℕ} {U : Sampler d} {f : Space d → ℝ} {B D ξ r : ℝ}

def pilot (U : Sampler d) (B : ℝ) (k : ℕ) (a : Arm) :=
  Pilot.estimator U (Pilot.publicL (rem B (stage k a))) (accuracy k) (accuracy k)

def tempered (B : ℝ) (f : Space d → ℝ) (k : ℕ) (a : Arm) (x : Space d) :=
  factor B k a * f x

def estimate (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) (a : Arm) :=
  (pilot U B k a).out (tempered B f k a)

def charge (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) (a : Arm) :=
  (pilot U B k a).count (tempered B f k a)

def entry (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) (u : Seeds) :=
  combine fun a => estimate U B f k a (u a)

def entryWork (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) (u : Seeds) :=
  ∑ a, charge U B f k a (u a)

def cellLaw (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) :=
  seedsLaw.map (entry U B f k)

theorem tempered_measurable (B : ℝ) (hf : Measurable f) (k : ℕ) (a : Arm) :
    Measurable (tempered B f k a) := measurable_const.mul hf

theorem estimate_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) (a : Arm) :
    Measurable (estimate U B f k a) :=
  Policy.out_measurable _ (tempered_measurable B hf k a)

theorem charge_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) (a : Arm) :
    Measurable (charge U B f k a) :=
  Policy.count_measurable _ (tempered_measurable B hf k a)

theorem entry_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) :
    Measurable (entry U B f k) :=
  combine_measurable.comp (Measurable.of_eval fun a =>
    (estimate_measurable U B hf k a).comp (measurable_pi_apply a))

theorem entryWork_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) :
    Measurable (entryWork U B f k) :=
  Finset.measurable_sum _ (f := fun a (u : Seeds) => charge U B f k a (u a))
    (fun a _ => (charge_measurable U B hf k a).comp (measurable_pi_apply a))

theorem cellLaw_probability (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) :
    IsProbabilityMeasure (cellLaw U B f k) :=
  (Measure.isProbabilityMeasure_map_iff (entry_measurable U B hf k).aemeasurable).2 inferInstance

/-- The smallness condition used by the array is just (1+B)ξ ≤ 1. -/
structure Assumptions (U : Sampler d) (B ξ r D : ℝ) (f : Space d → ℝ) : Prop where
  budget : 0 < B
  nonneg : 0 ≤ ξ
  small : (1+B)*ξ ≤ 1
  observed : IsObserved B ξ f
  moment : 1 ≤ r
  cost : 0 ≤ D
  unit : ExactOn U 1 ξ r D

namespace Assumptions

theorem le_one (h : Assumptions U B ξ r D f) : ξ ≤ 1 := by
  have := mul_nonneg h.budget.le h.nonneg
  linarith [h.small]

theorem pilot_spec (h : Assumptions U B ξ r D f) (k : ℕ) (a : Arm) :
    (∀ᵐ t ∂seedLaw, (pilot U B k a).Terminates (tempered B f k a) t) ∧
    1-accuracy k ≤ seedLaw.real {t | |estimate U B f k a t - logZ (tempered B f k a)| ≤ accuracy k} ∧
    (pilot U B k a).cost r (tempered B f k a) ≤
      ENNReal.ofReal (Pilot.pilotConstant (Pilot.unitCost D) *
        Pilot.pilotScale (rem B (stage k a)) (accuracy k) (accuracy k)) :=
  Pilot.pilot_for_unit (rem_nonneg _ _) h.le_one h.moment h.cost h.unit
    (accuracy_pos k) (accuracy_le k) (accuracy_pos k) (accuracy_small k) _
    (scaled_observed h.budget h.nonneg h.observed (factor_abs B k a))

end Assumptions

end GaussianTilts.Normalizer
