module
public import GaussianTilts.BalancedScalar

@[expose] public section

/-! Dimension-free Gaussian prices for the first gate and all subsequent dyadic gates. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 1000000

theorem scale_density {z c r : ℝ} (hr : exp (-z^2/2) ≤ r)
    (hc : Miss.pdf z ≤ c) (j : ℕ) :
    Miss.pdf (z*2^j) ≤ c*r^j := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    have he : Miss.pdf (z*2^j*2) ≤ Miss.pdf (z*2^j)*exp (-z^2/2) := by
      rw [Miss.pdf,Miss.pdf,mul_assoc _ (exp _) (exp _),← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      have hh : z^2 ≤ (z*2^j)^2 := by
        rw [mul_pow]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
      nlinarith [sq_nonneg (z*2^j)]
    exact he.trans (mul_le_mul ih hr (exp_pos _).le ((Miss.pdf_pos _).le.trans ih))

theorem scale_survival {z c r : ℝ} (hz : 0 < z) (hr : exp (-z^2/2) ≤ r)
    (hc : Miss.pdf z ≤ z*c) (j : ℕ) :
    survival (z*2^j) ≤ c*r^j := by
  have he := scale_density hr hc j
  rw [mul_assoc] at he
  refine le_of_mul_le_mul_left (le_trans ?_ ((survival_mills _).trans he)) hz
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hz.le
    (one_le_pow₀ (by norm_num))) measureReal_nonneg

theorem small_density {z : ℝ} (hz : 4 ≤ z) : Miss.pdf z ≤ 0.01 := by
  refine le_trans (density_cap (p := 0.001) ?_) (by norm_num)
  refine le_trans (b := exp (-8)) (exp_le_exp.mpr ?_) ?_
  · nlinarith
  apply exp_reduce (y := 0.607) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem small_excess {z u : ℝ} (hz : 4 ≤ z) (hu : z + 0.01 ≤ u) : excess z ≤ u := by
  rw [excess_formula]
  have hn : 0 ≤ survival z := measureReal_nonneg
  nlinarith [small_density hz]

def quantile : ℕ → ℝ
  | 0 => 6.54
  | j+1 => 10 * 2^j

theorem quantile_valid (i : ℕ) : excess (quantile i) ≤ threshold i := by
  apply small_excess
  · cases i with
    | zero => norm_num [quantile]
    | succ j => rw [quantile]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
  cases i with
  | zero => norm_num [quantile,threshold]
  | succ j =>
    rw [quantile,threshold,s]
    change 10 * 2^j + 0.01 ≤ 2.8*(3.6*2^j)
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]

theorem first_reference : survival (quantile 0) ≤ 0.000000000032 := by
  have he : exp (-6.54^2/2) ≤ 0.00000000052 := by
    rw [show (-6.54^2/2:ℝ) = 2*(-6.54^2/4) by ring,two_mul,exp_add,← sq]
    refine le_trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp (-6.54^2/4) ≤ 0.0000228 from ?_) 2) (by norm_num)
    apply exp_reduce (y := 0.5126) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
  rw [quantile]
  linarith [survival_mills 6.54,density_cap he]

theorem later_reference (j : ℕ) :
    survival (quantile (j+1)) ≤ 0.00000000000000000000001 * 0.0000000000000001^j := by
  have he : exp (-10^2/2) ≤ 0.00000000000000000000022 := by
    rw [show (-10^2/2:ℝ) = 2*(-25) by ring,two_mul,exp_add,← sq,
      show (-25:ℝ) = 2*(-12.5) by ring,two_mul,exp_add,← sq]
    refine le_trans (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (exp_pos _).le
      (show exp (-12.5) ≤ 0.0000038 from ?_) 2) 2) (by norm_num)
    apply exp_reduce (y := 0.458) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
  exact scale_survival (by norm_num : (0:ℝ) < 10)
    (he.trans (by norm_num)) ((density_cap he).trans (by norm_num)) j

theorem later_price (j : ℕ) {u : ℝ} (hu : u ≤ 5.415 * 2^j) :
    psi (quantile (j+1)-u) ≤ 0.0000029 * 0.00155^j := by
  have he : exp (-4.55^2/2) ≤ 0.0000325 := by
    apply exp_reduce (y := 0.524) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
  refine le_trans (psi_le_survival (z := 4.55*2^j) ?_)
    (scale_survival (by norm_num) (he.trans (by norm_num))
      ((density_cap he).trans (by norm_num)) _)
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [quantile]
  apply small_excess <;> linarith

theorem first_price₁ : psi (quantile 0 - drift (halfCount fast 0) (tilt 0 false)) ≤ 0.000062 := by
  refine le_trans (psi_anti (a := 3.841) ?_) ?_
  · rw [quantile]; linarith [first_drift]
  apply psi_cert (z := 3.84) (y := 0.6307789) (p := 0.000250615216) <;>
    norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem first_price₂ : psi (quantile 0 - drift (halfCount fast 0) (tilt 0 true)) ≤ 0.149 := by
  refine le_trans (psi_anti (a := 1.125) ?_) ?_
  · rw [quantile]; linarith [second_drift]
  apply psi_cert (z := 1.048) (y := 0.9662604) (p := 0.230398579373) <;>
    norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem first_price₃ (b : Bool) :
    psi (quantile 0 - drift (halfCount fast 1) (tilt 1 b)) ≤ 0.0084 := by
  refine le_trans (psi_anti (a := 2.4) ?_) ?_
  · have h := drift_at_most (halfCount_pos fast 1) (tilt_nonneg 1 b)
    have he : tilt 1 b ≤ 4.14 := by cases b <;> norm_num [tilt,s,fast]
    rw [quantile]; linarith
  apply psi_cert (z := 2.397) (y := 0.835646) (p := 0.022559543885) <;>
    norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

end GaussianTilts.Paper.Balanced.Wrapper
