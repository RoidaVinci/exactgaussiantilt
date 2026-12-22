module

public import GaussianTilts.JointAccuracy

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {l A ε : ℝ}

def moveFactor := 2*(1+gapConstant 1)*log 8 + 1

theorem moveFactor_pos : 0 < moveFactor := by
  have := gapConstant_positive 1
  have := log_pos (show (1:ℝ) < 8 by norm_num)
  unfold moveFactor
  positivity

theorem length_bound (hl : 0 < l) (L : ℝ) :
    (length L:ℝ)+l ≤ (moveFactor+l)*scale (L^2) := by
  have hp := mixTime_pos L 1
  have hlog := log_pos (show (1:ℝ) < 8 by norm_num)
  have h : (length L:ℝ) < 2*mixTime L 1 * log 8 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  unfold mixTime at h
  unfold moveFactor
  linarith only [h,scale_one_le L,mul_le_mul_of_nonneg_left (scale_one_le L) hl.le]

def coefficient (l A : ℝ) := (l*A+321*(moveFactor+l)+2)/l

def budget (l A L ε : ℝ) := ⌈coefficient l A * scale (L^2) * z ε⌉₊

theorem coefficient_pos (hl : 0 < l) (hA : 0 < A) : 0 < coefficient l A := by
  have := moveFactor_pos
  unfold coefficient
  positivity

theorem budget_upper (hl : 0 < l) (hA : 0 < A) (hz : 1 ≤ z ε) (L : ℝ) :
    (budget l A L ε:ℝ) ≤ (coefficient l A+1)*scale (L^2)*z ε := by
  have := coefficient_pos hl hA
  have := scale_pos (L^2)
  have hz' : 0 < z ε := by linarith
  have h : (budget l A L ε:ℝ) < coefficient l A * scale (L^2) * z ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith only [h, one_le_mul_of_one_le_of_one_le (scale_one_le L) hz]

theorem budget_lower (hl : 0 < l) (hz : 1 ≤ z ε) (A L : ℝ) :
    l*(A*scale (L^2)*z ε)+(rounds ε:ℝ)*((length L:ℝ)+l) -
      l*budget l A L ε ≤ -2*z ε := by
  have hz' : 0 < z ε := by linarith
  have ht := mul_le_mul (rounds_bound hz) (length_bound hl L) (by positivity) (by positivity)
  have hn : coefficient l A * scale (L^2) * z ε ≤ budget l A L ε := Nat.le_ceil _
  have hb := mul_le_mul_of_nonneg_left hn hl.le
  rw [← mul_assoc, ← mul_assoc,coefficient,mul_div_cancel₀ _ hl.ne'] at hb
  linarith only [hb,ht,mul_le_mul_of_nonneg_right (scale_one_le L) hz'.le]

end GaussianTilts.Joint
