module

public import GaussianTilts.Additional
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

/-- A finite lower sum for log 5. -/
theorem log_five_lower : (1.6094:ℝ) ≤ Real.log 5 := by
  have h := Real.sum_range_le_log_div (x := (2:ℝ)/3) (by norm_num) (by norm_num) 12
  rw [show (1+(2:ℝ)/3)/(1-2/3) = 5 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem numeric_four :
    ENNReal.ofReal (1.0085 : ℝ) <
      ENNReal.ofReal (√(π/2) * Real.log (1+(4:ℝ)) / √(4:ℝ)) := by
  have h : (1.25329:ℝ) ≤ √(π/2) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d4])
  have hf : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show 1+(4:ℝ) = 5 by norm_num,hf]
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr
  linarith [mul_le_mul h log_five_lower (by norm_num) (Real.sqrt_nonneg _)]

theorem leading_four :
    ENNReal.ofReal (√(π/2) * Real.log (1+(4:ℝ)) / √(4:ℝ)) ≤ leading 0 := by
  have he : 1/((0:ℝ)+1/(1+4)) = 1+4 := by norm_num
  unfold leading
  exact le_iSup_of_le (4:ℝ) (le_iSup_of_le (by norm_num : (0:ℝ) < 4) (by rw [he]))

end GaussianTilts.Miss
