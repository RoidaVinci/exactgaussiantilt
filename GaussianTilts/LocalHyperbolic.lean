module

public import GaussianTilts.LocalSigns
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Deterministic estimates for the hyperbolic sign change. -/

theorem log_cosh_difference (x y : ℝ) :
    Real.log (Real.cosh x) - Real.log (Real.cosh y) ≤ |x-y| := by
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_log (Real.cosh_pos _), Real.exp_add,
    Real.exp_log (Real.cosh_pos _), Real.cosh_eq, Real.cosh_eq, ← mul_div_assoc, mul_add,
    ← Real.exp_add, ← Real.exp_add]
  exact div_le_div_of_nonneg_right
    (add_le_add (Real.exp_le_exp.mpr (by linarith [le_abs_self (x-y)]))
      (Real.exp_le_exp.mpr (by linarith [neg_le_abs (x-y)]))) (by norm_num)

theorem log_cosh_lip (x y : ℝ) :
    |Real.log (Real.cosh x) - Real.log (Real.cosh y)| ≤ |x-y| := by
  refine abs_le.mpr ⟨?_, log_cosh_difference _ _⟩
  linarith [log_cosh_difference y x, abs_sub_comm y x]

theorem log_signFactor_lip (x y : ℝ) (s : Bool) :
    |Real.log (signFactor x s) - Real.log (signFactor y s)| ≤ 2*|x-y| := by
  rw [signFactor_log, signFactor_log, sub_sub_sub_comm, ← mul_sub, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (log_cosh_lip _ _))
  simp [abs_mul]

theorem log_density_lip {m : ℕ} (u v : Fin m → ℝ) (ε : Signs m) :
    |Real.log (density u ε) - Real.log (density v ε)| ≤ 2*∑ i, |u i - v i| := by
  rw [density, density, Real.log_prod (fun _ _ => (signFactor_pos _ _).ne'),
    Real.log_prod (fun _ _ => (signFactor_pos _ _).ne'), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => log_signFactor_lip _ _ _)

private theorem cosh_deriv (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  rw [show Real.cosh = (fun t => (Real.exp t + Real.exp (-t))/2) from funext Real.cosh_eq,
    Real.sinh_eq]
  simpa [sub_eq_add_neg] using
    ((Real.hasDerivAt_exp x).add ((hasDerivAt_id' x).neg.exp)).div_const 2

private theorem sinh_deriv (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  rw [show Real.sinh = (fun t => (Real.exp t - Real.exp (-t))/2) from funext Real.sinh_eq,
    Real.cosh_eq]
  simpa [sub_eq_add_neg] using
    ((Real.hasDerivAt_exp x).sub ((hasDerivAt_id' x).neg.exp)).div_const 2

private def deficit (x : ℝ) := x^2/2 - Real.log (Real.cosh x)

private theorem deficit_deriv (x : ℝ) :
    HasDerivAt deficit (x - Real.sinh x / Real.cosh x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).div_const 2).sub
    ((cosh_deriv x).log (Real.cosh_pos x).ne'))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, show (2:ℝ)*x/2 = x by ring] at h
  exact h

private theorem deficit_second (x : ℝ) :
    HasDerivAt (deriv deficit) (1 - 1 / Real.cosh x ^ 2) x := by
  have h := (hasDerivAt_id' x).sub ((sinh_deriv x).div (cosh_deriv x) (Real.cosh_pos x).ne')
  rw [show deriv deficit = (fun y => y - Real.sinh y / Real.cosh y) from
    funext fun y => (deficit_deriv y).deriv]
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at h
  exact h

private theorem deficit_convex : ConvexOn ℝ Set.univ deficit := by
  refine convexOn_of_deriv2_nonneg' (convex_univ)
    (fun x _ => (deficit_deriv x).differentiableAt.differentiableWithinAt)
    (fun x _ => (deficit_second x).differentiableAt.differentiableWithinAt) ?_
  intro x _
  rw [Function.iterate_succ_apply', Function.iterate_one, (deficit_second x).deriv]
  exact sub_nonneg.mpr (div_le_self (by norm_num)
    (by linarith [Real.cosh_sq x, sq_nonneg (Real.sinh x)]))

theorem log_cosh_le (x : ℝ) : Real.log (Real.cosh x) ≤ x^2/2 := by
  have h := deficit_convex.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1:ℝ)/2*x + 1/2*(-x) = 0 by ring] at h
  simp only [deficit, Real.cosh_neg, neg_sq, Real.cosh_zero, Real.log_one] at h
  linarith

theorem log_cosh_power (u : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Real.log (Real.cosh (p*u)) - p*Real.log (Real.cosh u) ≤ p*(p-1)*u^2/2 := by
  have hp' : 0 < p := by linarith
  have h := deficit_convex.2 (Set.mem_univ (p*u)) (Set.mem_univ (0:ℝ))
    (inv_nonneg.mpr hp'.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    inv_mul_cancel_left₀ hp'.ne'] at h
  have h₀ : deficit 0 = 0 := by simp [deficit]
  rw [h₀, mul_zero, add_zero, ← div_eq_inv_mul, le_div_iff₀ hp'] at h
  unfold deficit at h
  linarith

theorem sign_density_moment_le {m : ℕ} (u : Fin m → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ε, (density u ε)^p ∂fair m) ≤
      Real.exp (p*(p-1)/2 * ∑ i, (u i)^2) := by
  rw [sign_density_moment, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀
    (fun i _ => div_nonneg (Real.cosh_pos _).le (Real.rpow_nonneg (Real.cosh_pos _).le _)) ?_
  intro i _
  have hpos := Real.rpow_pos_of_pos (Real.cosh_pos (u i)) p
  rw [← Real.log_le_iff_le_exp (div_pos (Real.cosh_pos _) hpos),
    Real.log_div (Real.cosh_pos _).ne' hpos.ne', Real.log_rpow (Real.cosh_pos _)]
  linarith [log_cosh_power (u i) hp]

end GaussianTilts.Local
