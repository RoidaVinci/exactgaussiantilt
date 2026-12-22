module

public import GaussianTilts.JointSample

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {ε : ℝ}

/-- The stopping rules are independent of the function and the dimension. -/
def z (ε : ℝ) := log (2/ε)
def visits (ε : ℝ) := ⌈4*z ε⌉₊
def rounds (ε : ℝ) := ⌈320*z ε⌉₊
def length (L : ℝ) := ⌈2*mixTime L 1 * log 8⌉₊

theorem one_le_z (he : 0 < ε) (hu : ε ≤ 1/2) : 1 ≤ z ε := by
  have h : 2 * 2 ≤ 2/ε := by rw [le_div_iff₀ he]; linarith
  refine le_trans ?_ (log_le_log (by norm_num) h)
  rw [log_mul (by norm_num) (by norm_num)]
  linarith [half_le_log_two]

theorem visits_bound (hz : 1 ≤ z ε) : ((visits ε + 1:ℕ):ℝ) ≤ 6*z ε := by
  rw [visits,Nat.cast_succ]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*z ε by linarith)]

theorem rounds_bound (hz : 1 ≤ z ε) : (rounds ε:ℝ) ≤ 321*z ε := by
  unfold rounds
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 320*z ε by linarith)]

theorem exp_bound (he : 0 < ε) (hu : ε ≤ 1/2) : 2 * exp (-2*z ε) ≤ ε/4 := by
  have h : exp (-2*z ε) = (ε/2)^2 := by
    rw [neg_mul,exp_neg,show 2*z ε = z ε+z ε by ring, exp_add,z,exp_log (by positivity)]
    field_simp
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left hu he.le]

theorem ideal_bound (he : 0 < ε) (hu : ε ≤ 1/2) : 2*(1/2)^visits ε ≤ ε/4 := by
  refine le_trans ?_ (exp_bound he hu)
  have h : 1/2 ≤ exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) h _).trans ?_)
    (by norm_num)
  rw [← exp_natCast_mul,exp_le_exp,visits]
  linarith [Nat.le_ceil (4*z ε)]

theorem stopping_bound (he : 0 < ε) (hu : ε ≤ 1/2) :
    err (visits ε+1) (rounds ε) ≤ ε/4 := by
  have hz := one_le_z he hu
  have h : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  have h' : 15/16 ≤ exp (-1/16) := by linarith [Real.add_one_le_exp (-1/16)]
  refine le_trans ?_ (exp_bound he hu)
  rw [err,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) h _) (pow_le_pow_left₀ (by norm_num) h' _)
    (by positivity) (by positivity)) ?_) (by norm_num)
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,exp_le_exp]
  have hq : 320*z ε ≤ rounds ε := Nat.le_ceil _
  linarith [visits_bound hz]

end GaussianTilts.Joint
