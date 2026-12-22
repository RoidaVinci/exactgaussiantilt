module

public import GaussianTilts.ProxExchange

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G t : ℝ} {V : E d → ℝ}

def ratio (t : ℝ) (V : E d → ℝ) (m x : E d) :=
  exp (V x - V (x + t • (x-m)))

theorem mass_dilate (h : admissible G V) (ht : 0 < t) (m : E d) :
    (∫ x, ratio t V m x ∂equilibrium V) = ((1+t)^d)⁻¹ := by
  have hp : 0 < massV V := integral_exp_pos h.2
  have he (x : E d) :
      exp (-V x) * ratio t V m x = exp (-V ((1+t) • (x-m) + m)) := by
    rw [ratio,← Real.exp_add,neg_add_eq_sub,
      show V x - V (x + t • (x-m)) - V x = -V (x + t • (x-m)) by ring,
      show (1+t) • (x-m) + m = x + t • (x-m) by module]
  rw [equilibrium_eq]
  simp_rw [he]
  rw [integral_sub_right_eq_self (fun x => exp (-V ((1+t) • x + m))) m,
    Measure.integral_comp_smul_of_nonneg volume (fun x => exp (-V (x+m))) (1+t)
      (hR := by positivity),finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,
    integral_add_right_eq_self (fun x => exp (-V x)) m]
  exact mul_div_cancel_right₀ _ hp.ne'

theorem ratio_lower (h : Lip G V) (ht : 0 < t) (m x : E d) :
    1 - t*G*‖x-m‖ ≤ ratio t V m x := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  have he := (le_abs_self _).trans (h (x + t • (x-m)) x)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at he
  linarith

theorem dimension_scalar (D : ℕ) (c : ℝ) (h : ∀ t : ℝ, 0 < t →
    1 - t*c ≤ ((1+t)^D)⁻¹) : D ≤ c := by
  have step (t : ℝ) (ht : 0 < t) : (D:ℝ) ≤ c*(1+D*t) := by
    have hp : 0 < 1+(D:ℝ)*t := by positivity
    have he := (h t ht).trans (inv_anti₀ hp
      (one_add_mul_le_pow (by linarith : -2 ≤ t) D))
    rw [← one_div,le_div_iff₀ hp] at he
    apply le_of_mul_le_mul_left _ ht
    linarith
  have lim : Tendsto (fun t : ℝ => c*(1+D*t)) (𝓝[>] 0) (𝓝 c) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => c*(1+D*t)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact step t ht

/-- A dilation bounds the first absolute moment without any
differentiability assumption on the potential. -/
theorem dimension_mean (h : admissible G V) (m : E d)
    (hi : Integrable (fun x => ‖x-m‖) (equilibrium V)) :
    d ≤ G * ∫ x, ‖x-m‖ ∂equilibrium V := by
  have := equilibrium_prob h
  refine dimension_scalar d _ fun t ht => ?_
  have hh := mass_dilate h ht m
  have hr : Integrable (ratio t V m) (equilibrium V) := by
    by_contra hn
    rw [integral_undef hn] at hh
    exact (ne_of_gt (by positivity : (0:ℝ) < ((1+t)^d)⁻¹)) hh.symm
  have he := integral_mono ((integrable_const 1).sub (hi.const_mul (t*G))) hr
    (ratio_lower h.1 ht m)
  simp only [Pi.sub_apply] at he
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul,hh,mul_assoc] at he
  exact he

end GaussianTilts.Paper.Prox
