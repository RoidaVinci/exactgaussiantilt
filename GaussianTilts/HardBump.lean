module

public import GaussianTilts.HardNormalizer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- An elementary upper bound is enough for the derivative estimates.
The finite power below is evaluated by the kernel. -/
theorem amplitude_bound : amplitude ≤ 70 := by
  have h₁ : exp (log 8 / 4) ≤ 7/4 := by
    have h : exp (log 8 / 4)^4 = 8 := by
      rw [← exp_natCast_mul]
      rw [show (↑(4:ℕ):ℝ)*(log 8 / 4) = log 8 by norm_num; ring,exp_log (by norm_num)]
    apply le_of_not_gt
    intro hb
    have ht := pow_lt_pow_left₀ hb (by norm_num) (by decide : (4:ℕ) ≠ 0)
    linarith
  have h₂ : exp (9*π/8) ≤ 40 := by
    have h : (35:ℝ)/36 ≤ exp (-(9*π/8)/128) := by
      linarith [Real.pi_lt_d2,Real.add_one_le_exp (-(9*π/8)/128)]
    have ht := pow_le_pow_left₀ (by norm_num) h 128
    rw [← exp_natCast_mul,show (↑(128:ℕ):ℝ)*(-(9*π/8)/128) = -(9*π/8) by norm_num; ring,
      Real.exp_neg] at ht
    have hu : (1:ℝ)/40 ≤ (exp (9*π/8))⁻¹ := le_trans (by norm_num : (1:ℝ)/40 ≤ (35/36)^128) ht
    rw [one_div] at hu
    exact (inv_le_inv₀ (by norm_num : (0:ℝ)<40) (exp_pos _)).mp hu
  rw [amplitude,exp_add]
  exact (mul_le_mul h₁ h₂ (exp_pos _).le (by norm_num)).trans (by norm_num)

def bump (x : ℝ) := amplitude * exp (-beta*x^2)
def bumpD (x : ℝ) := bump x * (-2*beta*x)
def bumpDD (x : ℝ) := bump x * (4*beta^2*x^2-2*beta)

theorem bump_pos (x : ℝ) : 0 < bump x := mul_pos amplitude_pos (exp_pos _)

theorem bump_bound (x : ℝ) : bump x ≤ 70 := by
  have hb : -beta*x^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr beta_pos.le) (sq_nonneg _)
  exact (mul_le_of_le_one_right amplitude_pos.le (exp_le_one_iff.mpr hb)).trans amplitude_bound

theorem bump_deriv (x : ℝ) : HasDerivAt bump (bumpD x) x := by
  have h := ((((hasDerivAt_id' x).fun_pow 2).const_mul (-beta)).exp).const_mul amplitude
  unfold bumpD bump
  convert h using 1
  norm_num
  ring

theorem bump_deriv₂ (x : ℝ) : HasDerivAt bumpD (bumpDD x) x := by
  have h := (bump_deriv x).mul ((hasDerivAt_id' x).const_mul (-2*beta))
  unfold bumpDD
  convert h using 1
  · rfl
  unfold bumpD
  ring

theorem bump_mul_bound (x : ℝ) (w : ℝ)
    (h : w ≤ 1 + beta*x^2) : bump x * w ≤ 70 := by
  have h' : w ≤ exp (beta*x^2) := h.trans (by linarith [Real.add_one_le_exp (beta*x^2)])
  refine (mul_le_mul_of_nonneg_left h' (bump_pos x).le).trans ?_
  rw [bump,mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]
  exact amplitude_bound

theorem bumpD_bound (x : ℝ) : |bumpD x| ≤ 1/4 := by
  have h : 600*beta*|x| ≤ 1 + beta*x^2 := by
    unfold beta
    nlinarith [sq_nonneg (|x|-300),sq_abs x]
  have hb := beta_pos
  have ht := bump_mul_bound x _ h
  rw [bumpD,abs_mul,abs_of_pos (bump_pos x),abs_mul,abs_of_neg (by linarith : -2*beta < 0)]
  linarith

theorem bumpDD_bound (x : ℝ) : |bumpDD x| ≤ 1/100 := by
  have hb := beta_pos
  have ht := bump_mul_bound x (beta*x^2) (by linarith)
  have hx := bump_bound x
  rw [bumpDD,abs_mul,abs_of_pos (bump_pos x)]
  have hs : |4*beta^2*x^2-2*beta| ≤ 4*beta^2*x^2 + 2*beta :=
    abs_sub_le_iff.mpr ⟨by linarith,by linarith [show 0 ≤ beta^2*x^2 by positivity]⟩
  refine (mul_le_mul_of_nonneg_left hs (bump_pos x).le).trans ?_
  unfold beta at ht ⊢
  linarith

end GaussianTilts.Paper.Hard
