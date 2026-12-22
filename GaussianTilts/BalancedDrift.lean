module

public import GaussianTilts.BalancedStein

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

theorem energy_complement (hn : 0 < n) (l : ℝ) :
    (∫ x, ‖centre n l x‖^2 ∂stdGaussian (E (2*n))) = 1 - energy n l := by
  unfold energy uncertainty
  rw [integral_sub (integrable_const _) (centre_sq_integrable hn l)]
  simp

theorem energy_square (hn : 0 < n) (l a d : ℝ) :
    0 ≤ d^2 * (1 - energy n l) - 2 * d * a * (l * energy n l) +
      a^2 * (2 * n - 1) := by
  have h (x : E (2*n)) : 0 ≤ d^2 * ‖centre n l x‖^2 - 2 * d * a * ⟪centre n l x,x⟫ +
      a^2 * ‖recenter n x‖^2 := by
    have hsq := sq_nonneg ‖d • centre n l x - a • recenter n x‖
    simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right,centre_recenter] at hsq
    linarith
  have hi : 0 ≤ ∫ x, d^2 * ‖centre n l x‖^2 - 2 * d * a * ⟪centre n l x,x⟫ +
      a^2 * ‖recenter n x‖^2 ∂stdGaussian (E (2*n)) := integral_nonneg h
  have h₁ := (centre_sq_integrable hn l).const_mul (d^2)
  have h₂ := (centre_integrable hn l).const_mul (2 * d * a)
  have h₃ := (recenter_sq_integrable hn).const_mul (a^2)
  rw [integral_add (h₁.sub' h₂) h₃,integral_sub h₁ h₂] at hi
  simpa only [integral_const_mul,centre_energy hn,energy_complement hn,recenter_mean hn] using hi

theorem dimension_pos (hn : 0 < n) : 0 < 2 * (n:ℝ) - 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem energy_quadratic (hn : 0 < n) (l : ℝ) :
    l^2 * (energy n l)^2 ≤ (2 * n - 1) * (1 - energy n l) := by
  apply le_of_mul_le_mul_left _ (dimension_pos hn)
  linarith only [energy_square hn l (l * energy n l) (2 * (n:ℝ) - 1)]

theorem variance_root {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (h : a * e^2 ≤ d * (1 - e)) :
    e ≤ 2 / (1 + √(1 + 4*a/d)) := by
  let s := √(1 + 4*a/d)
  have hs : 0 ≤ s := sqrt_nonneg _
  let m := 2 / (1+s)
  have hm : 0 < m := by unfold m; positivity
  have hsq : d * s^2 = d + 4*a := by
    rw [show s^2 = 1 + 4*a/d from Real.sq_sqrt (by positivity)]
    field_simp
  have he : a * m^2 = d * (1 - m) := by
    unfold m
    field_simp
    linarith only [hsq]
  change e ≤ m
  by_contra! hlt
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hlt.le 2) ha
  linarith only [h,h',he,mul_lt_mul_of_pos_left hlt hd]

theorem drift_nonneg (n : ℕ) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ drift n l :=
  mul_nonneg hl (sqrt_nonneg _)

theorem entropy_drift (ls : Gross) (hn : 0 < n) (ε : Word n) (l : ℝ) :
    2 * entropy ε l ≤ drift n l ^ 2 := by
  have h := variance_root (sq_nonneg l) (dimension_pos hn) (energy_quadratic hn l)
  rw [drift,mul_pow,Real.sq_sqrt (by positivity)]
  exact (entropy_energy ls hn ε l).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

end GaussianTilts.Paper.Balanced
