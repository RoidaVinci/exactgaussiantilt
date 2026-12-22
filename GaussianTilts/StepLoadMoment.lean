module

public import GaussianTilts.StepTriggered
public import GaussianTilts.LocalInterface
public import GaussianTilts.RecordLoad

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Step

/-! A uniform 9/4 moment for the short-step score. The estimate uses no
independence between the pilot decision and the distinguished candidate. -/

open Allocation (Operations)

def stepMoment : ℝ := 2^(9/4:ℝ)*((Real.exp 2)^(9/4:ℝ) + Local.momentCap)

theorem stepMoment_nonneg : 0 ≤ stepMoment := by
  have := zero_le_one.trans Local.momentCap_ge
  unfold stepMoment
  positivity

private theorem power_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z ≤ x+y) :
    z^(9/4:ℝ) ≤ 2^(9/4:ℝ)*(x^(9/4:ℝ)+y^(9/4:ℝ)) := by
  have hm : z ≤ 2*max x y := by linarith [le_max_left x y,le_max_right x y]
  refine (Real.rpow_le_rpow hz hm (by norm_num : (0:ℝ) ≤ 9/4)).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with hxy|hxy
  · rw [max_eq_right hxy]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hxy]
    exact le_add_of_nonneg_right (by positivity)

namespace Sensor

variable {d m : ℕ} {Ω U V R : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace R] (p : Sensor d Ω) {M : Operations (Space d) U V}
  {N : Operations (Space d) (Tape d Ω U m) R}
  {μ : Measure Ω} {η : Measure U} {ν : Measure V}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  {G : Space d → ℝ} {r B n : ℝ}

theorem forward_power_le (M : Operations (Space d) U V) (n : ℝ)
    (w : Space d) (t : Tape d Ω U m) :
    p.forward n M.S w t^(9/4:ℝ) ≤
      2^(9/4:ℝ)*((Real.exp 2)^(9/4:ℝ) + M.S w t.2.2^(9/4:ℝ)) := by
  have h₁ : 0 < M.S w t.2.2 := M.sPos _ _
  have h₂ := mul_nonneg (kappa_pos n).le (p.flag_nonneg (w,t.1))
  have h₃ := (mul_le_of_le_one_left (p.flag_nonneg (w,t.1)) (kappa_le n)).trans (p.flag_le (w,t.1))
  simp only [forward,score,attach_first]
  exact power_sum (Real.exp_pos _).le h₁.le (add_nonneg (p.R_pos _).le
    (mul_nonneg h₂ h₁.le)) (add_le_add (p.R_upper _) (mul_le_of_le_one_left h₁.le h₃))

theorem forward_power (μ : Measure Ω) [IsProbabilityMeasure μ]
    (he : Local.Estimate M η ν G r B) (hs : N.S = p.forward n M.S) :
    Integrable (fun z => N.S z.1 z.2 ^ (9/4:ℝ))
      ((gaussian d).prod (tapeLaw d μ m η)) ∧
      (∫ z, N.S z.1 z.2 ^ (9/4:ℝ) ∂(gaussian d).prod (tapeLaw d μ m η)) ≤ stepMoment := by
  let P := (gaussian d).prod (tapeLaw d μ m η)
  let V₀ := fun z : Space d × Tape d Ω U m => M.S z.1 z.2.2.2^(9/4:ℝ)
  have hp : MeasurePreserving (fun z : Space d × Tape d Ω U m => (z.1,z.2.2.2))
      P ((gaussian d).prod η) :=
    (MeasurePreserving.id (gaussian d)).prod (measurePreserving_snd.comp measurePreserving_snd)
  have hm : Measurable (fun z : Space d × U => M.S z.1 z.2^(9/4:ℝ)) :=
    M.measurableS.pow_const _
  have hi : Integrable V₀ P := (hp.integrable_comp hm.aestronglyMeasurable).mpr he.integrable
  have hb : (∫ z, V₀ z ∂P) ≤ Local.momentCap :=
    (Allocation.reindex_integral hp hm).trans_le he.moment
  have hdom := ((integrable_const ((Real.exp 2)^(9/4:ℝ))).add hi).const_mul (2^(9/4:ℝ))
  have hle (z : Space d × Tape d Ω U m) : N.S z.1 z.2 ^ (9/4:ℝ) ≤
      2^(9/4:ℝ)*((Real.exp 2)^(9/4:ℝ) + V₀ z) := by
    rw [hs]
    exact p.forward_power_le M n z.1 z.2
  have hx := hdom.mono_nonneg (N.measurableS.pow_const (9/4:ℝ)).aestronglyMeasurable
    (Eventually.of_forall fun z => Real.rpow_nonneg (N.sPos _ _).le _)
    (Eventually.of_forall hle)
  refine ⟨hx,(integral_mono hx hdom hle).trans ?_⟩
  rw [integral_const_mul, integral_add' (integrable_const _) hi,
    integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by positivity)

end Sensor

end GaussianTilts.Step
