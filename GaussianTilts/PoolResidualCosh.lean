module

public import GaussianTilts.PoolResidualReduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

/-! A rational lower bound for log cosh, and an upper bound on the
difference of the corresponding exponential and a Gaussian. -/

theorem compare {u v : ℝ → ℝ} (h : ∀ t, HasDerivAt u (v t) t)
    (h₀ : u 0 = 0) (h' : ∀ t, 0 ≤ t → 0 ≤ v t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ u x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ)) (f:=u) (f':=v)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt)
    (fun t ht => h' t (interior_subset ht))
  exact h₀.symm.trans_le (hm le_rfl hx hx)

theorem sinh_le {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x*cosh x - sinh x := by
  refine compare (u:=fun t => t*cosh t - sinh t) (v:=fun t => t*sinh t)
    (fun t => ?_) (by simp) (fun t ht => mul_nonneg ht (sinh_nonneg_iff.mpr ht)) hx
  convert (((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)) using 1
  ring

theorem tanh_lower {x : ℝ} (hx : 0 ≤ x) : 3*x/(3+x^2) ≤ tanh x := by
  have he : 0 ≤ (3+x^2)*sinh x - 3*x*cosh x := by
    refine compare (u:=fun t => (3+t^2)*sinh t - 3*t*cosh t)
      (v:=fun t => t*(t*cosh t-sinh t)) (fun t => ?_) (by simp)
      (fun t ht => mul_nonneg ht (sinh_le ht)) hx
    have h := hasDerivAt_id' t
    convert ((((h.pow 2).const_add 3).mul (hasDerivAt_sinh t)).sub
      ((h.const_mul 3).mul (hasDerivAt_cosh t))) using 1
    simp only [Pi.pow_apply]
    ring
  rw [tanh_eq_sinh_div_cosh,div_le_div_iff₀ (by positivity) (cosh_pos _)]
  linarith

theorem log_lower_right {x : ℝ} (hx : 0 ≤ x) : 3*x^2/(6+x^2) ≤ log (cosh x) := by
  apply sub_nonneg.mp
  refine compare (u:=fun t => log (cosh t) - 3*t^2/(6+t^2))
    (v:=fun t => tanh t - 36*t/(6+t^2)^2) (fun t => ?_) (by simp) (fun t ht => ?_) hx
  · have h := (hasDerivAt_id' t).pow 2
    convert ((hasDerivAt_cosh t).log (cosh_pos _).ne').sub
      ((h.const_mul 3).div (h.const_add 6) (by simp; positivity)) using 1
    simp only [Pi.pow_apply,tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · refine sub_nonneg.mpr (le_trans ?_ (tanh_lower ht))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ 3*t*t^4 by positivity]

theorem log_lower (x : ℝ) : 3*x^2/(6+x^2) ≤ log (cosh x) := by
  rcases le_total 0 x with h|h
  · exact log_lower_right h
  · simpa using log_lower_right (neg_nonneg.mpr h)

def shape (b x : ℝ) := exp (-b*log (cosh x))

theorem shape_pos (b x : ℝ) : 0 < shape b x := exp_pos _

theorem shape_m (b : ℝ) : Measurable (shape b) :=
  (measurable_const.mul continuous_cosh.measurable.log).exp

theorem shape_quad {b : ℝ} (hb : 0 < b) (x : ℝ) :
    shape b x ≤ (6+x^2)/(6+(1+3*b)*x^2) := by
  have he : 1 + b*(3*x^2/(6+x^2)) ≤ exp (b*log (cosh x)) := by
    rw [add_comm]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (log_lower x) hb.le) _).trans
      (add_one_le_exp _)
  rw [shape,neg_mul,exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 6+x^2 by positivity)
  field_simp at h
  linarith

theorem shape_envelope {b : ℝ} (hb : 0 < b) (x : ℝ) :
    shape b x ≤ exp (-b*x^2/2) + b*x^4/(12+2*(1+3*b)*x^2) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (add_one_le_exp (b*(log (cosh x)-x^2/2))) (shape_pos b x).le
  rw [show shape b x * exp (b*(log (cosh x)-x^2/2)) = exp (-b*x^2/2) by
    rw [shape,← exp_add]; congr 1; ring] at h₁
  have he : x^2/2 - log (cosh x) ≤ x^4/(2*(6+x^2)) := by
    refine (sub_le_sub_left (log_lower x) _).trans_eq ?_
    field_simp
    ring
  have h₂ := mul_le_mul_of_nonneg_left he (mul_pos (shape_pos b x) hb).le
  have h₃ : shape b x*b*(x^4/(2*(6+x^2))) ≤ b*x^4/(12+2*(1+3*b)*x^2) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (shape_quad hb x) hb.le)
      (by positivity : 0 ≤ x^4/(2*(6+x^2)))).trans_eq ?_
    field_simp
    ring
  linarith

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
