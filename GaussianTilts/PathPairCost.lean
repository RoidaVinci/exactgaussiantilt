module

public import GaussianTilts.PathDerived

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! A polynomial cost for the two normalizer calls on a short increment. -/

open Pilot
variable {d : ℕ} {B s h n ξ r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def accuracy (n : ℝ) := 1/(2*n^2)
def risk (n : ℝ) := Real.exp (-(n^2))/2
def pairConstant (D : ℝ) := 64 * pilotConstant (unitCost D)

theorem accuracy_mem (hn : 24 ≤ n) : 0 < accuracy n ∧ accuracy n ≤ 1 := by
  have hp : 0 < n := by linarith
  exact ⟨by unfold accuracy; positivity, (div_le_one (by positivity : 0 < 2*n^2)).mpr
    (by nlinarith)⟩

theorem risk_mem (hn : 24 ≤ n) : 0 < risk n ∧ risk n ≤ 1/4 := by
  unfold risk
  refine ⟨by positivity,?_⟩
  have h := Real.add_one_le_exp (n^2)
  have h' : 2 ≤ Real.exp (n^2) := by nlinarith
  rw [Real.exp_neg]
  have h'' := one_div_le_one_div_of_le (by norm_num) h'
  rw [one_div] at h''
  linarith

theorem log_risk_upper (hn : 24 ≤ n) : Real.log (1/risk n) ≤ 2*n^2 := by
  rw [risk,one_div,Real.log_inv, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_accuracy_upper (hn : 24 ≤ n) : Real.log (2/accuracy n) ≤ 4*n^2 := by
  have hp := (accuracy_mem hn).1
  refine (Real.log_le_sub_one_of_pos (show 0 < 2/accuracy n by positivity)).trans ?_
  rw [accuracy, one_div, div_inv_eq_mul]
  linarith

theorem pairConstant_pos (hD : 0 ≤ D) : 0 < pairConstant D :=
  mul_pos (by norm_num) (pilotConstant_pos (unitCost_nonneg hD))

theorem pair_price (B s : ℝ) (hn : 24 ≤ n) (hD : 0 ≤ D) :
    2 * (pilotConstant (unitCost D) * pilotScale (B-s) (accuracy n) (risk n)) ≤
      pairConstant D * n^8 * scale (B-s) := by
  have hp := pilotConstant_pos (unitCost_nonneg hD)
  have hs := scale_pos (B-s)
  have hq := (risk_mem hn).1
  have hq' := (risk_mem hn).2
  have hl : 0 ≤ Real.log (1/risk n) :=
    Real.log_nonneg ((one_le_div hq).mpr (by linarith))
  have h := mul_le_mul (log_accuracy_upper hn) (log_risk_upper hn) hl (by positivity)
  rw [pilotScale,mul_assoc (scale _ * _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hp.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold pairConstant accuracy
  rw [one_div, inv_inv]
  ring

theorem pilotScale_pos (B : ℝ) (hn : 24 ≤ n) :
    0 < pilotScale B (accuracy n) (risk n) := by
  obtain ⟨hp,hp'⟩ := accuracy_mem hn
  obtain ⟨hq,hq'⟩ := risk_mem hn
  have h₁ := Real.log_pos ((one_lt_div hp).mpr (by linarith : accuracy n < 2))
  have h₂ := Real.log_pos ((one_lt_div hq).mpr (by linarith : risk n < 1))
  have := scale_pos B
  unfold pilotScale
  positivity

def prefixPoint (B s : ℝ) (z : Space d × Space d) (v : Space d) := shift B s z.1 v
def suffixPoint (B s h : ℝ) (z : Space d × Space d) (v : Space d) :=
  shift B (s+h) (move B h z.1 z.2) v

theorem prefixPoint_m (d : ℕ) (B s : ℝ) :
    Measurable (Function.uncurry (prefixPoint (d := d) B s)) :=
  shift_m _ _ measurable_fst.fst measurable_snd

theorem suffixPoint_m (d : ℕ) (B s h : ℝ) :
    Measurable (Function.uncurry (suffixPoint (d := d) B s h)) :=
  shift_m _ _ (move_m _ _ measurable_fst.fst measurable_fst.snd) measurable_snd

def stepPilot (P : Sampler d) (B s n : ℝ) :=
  estimator P (publicL (B-s)) (accuracy n) (risk n)

def stagePrice (D B s n : ℝ) := pilotConstant (unitCost D) * pilotScale (B-s) (accuracy n) (risk n)

namespace Segment
variable (H : Segment B s h n)
include H

theorem prefix_observed (hf : IsObserved B ξ f) (z : Space d × Space d) :
    IsObserved (B-s) ξ (derived f (prefixPoint B s) z) := H.before hf _

theorem suffix_observed (hf : IsObserved B ξ f) (z : Space d × Space d) :
    IsObserved (B-s) ξ (derived f (suffixPoint B s h) z) := by
  obtain ⟨hm,u,hu,he⟩ := H.after hf z.1 z.2
  exact ⟨hm,u,hu.mono (Real.sqrt_le_sqrt (sub_le_self _ H.pos.le)),he⟩

theorem stage_pilot (hn : 24 ≤ n) (hξ : ξ ≤ 1)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) :
    PilotOn (stepPilot P B s n) (B-s) ξ (accuracy n) (risk n) r (pilotConstant (unitCost D)) :=
  pilot_for_unit (sub_nonneg.mpr H.remaining.le) hξ hr hD hP
    (accuracy_mem hn).1 (accuracy_mem hn).2 (risk_mem hn).1 (risk_mem hn).2

theorem feasible {a : Space d × Space d → Space d → Space d}
    (hn : 24 ≤ n) (hξ : ξ ≤ 1)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D)
    (ha : ∀ z, IsObserved (B-s) ξ (derived f a z)) :
    Feasible (stepPilot P B s n) f a r (stagePrice D B s n) := by
  have hp := H.stage_pilot hn hξ hr hD hP
  exact ⟨fun z => (hp _ (ha z)).1,fun z =>
    (Allocation.queryCost_eq seedLaw ((stepPilot P B s n).count_measurable (ha z).1)
      (zero_lt_one.trans_le hr)).trans_le (hp _ (ha z)).2.2,
    (mul_pos (pilotConstant_pos (unitCost_nonneg hD)) (pilotScale_pos _ hn)).le⟩

end Segment
end GaussianTilts.Path
