module

public import GaussianTilts.NormalizerProgram
public import GaussianTilts.NormalizerDecay

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Work constants for the pilot array. Two logarithms are bounded by their
arguments, leaving a summable degree-ten polynomial times exp(−k/8). -/

variable {B D : ℝ}

def fee (D B : ℝ) (k : ℕ) :=
  (8192 * Pilot.pilotConstant (Pilot.unitCost D)) *
    ((copies k : ℝ) ^ 4 * Real.exp (-(k:ℝ)/8)) * scale B

def costConstant (D : ℝ) :=
  8 * (8192 * Pilot.pilotConstant (Pilot.unitCost D)) * ∑' k, decay 10 (1/8) k

theorem fee_pos (hD : 0 ≤ D) (B : ℝ) (k : ℕ) : 0 < fee D B k := by
  have h₁ := Pilot.pilotConstant_pos (Pilot.unitCost_nonneg hD)
  have h₂ := copies_coe_pos k
  have h₃ := scale_pos B
  unfold fee
  positivity

theorem costConstant_pos (hD : 0 ≤ D) : 0 < costConstant D := by
  have h₁ := Pilot.pilotConstant_pos (Pilot.unitCost_nonneg hD)
  have h₂ := decay_tsum_pos 10 (a := 1/8) (by norm_num)
  unfold costConstant
  positivity

theorem scale_arm (i : Cell B) (a : Arm) :
    scale (rem B (stage (index i) a)) ≤ Real.exp (-(index i:ℝ)/8) * scale B :=
  scale_decay (Nat.cast_nonneg _) ((rem_antitone B (le_stage _ _)).trans_eq (rem_eq i))

theorem pilot_log_bound (k : ℕ) :
    (accuracy k)⁻¹ ^ 2 * Real.log (2/accuracy k) * Real.log (1/accuracy k)
      ≤ 8192 * (copies k : ℝ) ^ 4 := by
  have h := accuracy_pos k
  have h1 : 1 ≤ 2/accuracy k := (one_le_div h).mpr (by linarith [accuracy_le k])
  have h2 : 1 ≤ 1/accuracy k := (one_le_div h).mpr (accuracy_le k)
  have hu : Real.log (2/accuracy k) ≤ 2/accuracy k :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hv : Real.log (1/accuracy k) ≤ 1/accuracy k :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hl := Real.log_nonneg h1
  have hm := Real.log_nonneg h2
  refine le_trans (b := (accuracy k)⁻¹ ^ 2 * (2/accuracy k) * (1/accuracy k)) (by gcongr) ?_
  simp only [accuracy,one_div,inv_inv,div_inv_eq_mul]
  exact le_of_eq (by ring)

theorem pilot_fee (hD : 0 ≤ D) (i : Cell B) (a : Arm) :
    Pilot.pilotConstant (Pilot.unitCost D) *
      Pilot.pilotScale (rem B (stage (index i) a)) (accuracy (index i)) (accuracy (index i)) ≤
      fee D B (index i) := by
  have hc := Pilot.pilotConstant_pos (Pilot.unitCost_nonneg hD)
  have hs := scale_pos (rem B (stage (index i) a))
  unfold Pilot.pilotScale
  rw [mul_assoc (scale _) _ _,mul_assoc (scale _) _ _]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pilot_log_bound (index i)) hs.le) hc.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (scale_arm i a) (by positivity)) hc.le).trans_eq ?_
  unfold fee
  ring

theorem sum_fee (hD : 0 ≤ D) (B : ℝ) :
    (∑ i : Cell B, 8 * fee D B (index i)) ≤ costConstant D * scale B := by
  let K := 8 * (8192 * Pilot.pilotConstant (Pilot.unitCost D))
  have hpos := Pilot.pilotConstant_pos (Pilot.unitCost_nonneg hD)
  have hK : 0 < K := by unfold K; positivity
  have he (k : ℕ) : (copies k : ℝ) * (8 * fee D B k) =
      K * decay 10 (1/8) k * scale B := by
    unfold K fee decay copies
    push_cast
    rw [show -(k:ℝ)/8 = -(1/8:ℝ)*k by ring]
    ring
  rw [sum_cells (B := B) (fun k => 8 * fee D B k)]
  simp_rw [he]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      ((decay_summable 10 (a := 1/8) (by norm_num)).sum_le_tsum _
        (fun k _ => (decay_pos _ _ k).le)) hK.le) (scale_pos B).le

end GaussianTilts.Normalizer
