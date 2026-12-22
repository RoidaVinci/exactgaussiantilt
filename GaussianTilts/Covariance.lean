module

public import GaussianTilts.IntegrationByParts

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Interpolation
variable {d : ℕ}

def shifted (G : Test d) (t : ℝ) (x : Space d) : Test d where
  f y := G (arc (-t) (x,y))
  A := G.A
  K := G.K
  bound _ := G.bound _
  lip := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    refine (G.lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ G.K.coe_nonneg)
    simp only [arc, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Real.abs_sin_le_one t)

set_option maxHeartbeats 650000 in
theorem shifted_fd_le (G : Test d) {x y : Space d} {t : ℝ} (ht : 0 ≤ Real.sin t)
    (hf : DifferentiableAt ℝ G.f (arc (-t) (x,y))) :
    ‖fderiv ℝ (shifted G t x).f y‖ ≤ Real.sin t * ‖fderiv ℝ G.f (arc (-t) (x,y))‖ := by
  let F := fun u : Space d => arc (-t) (x,u)
  have h : HasFDerivAt F (Real.sin (-t) • ContinuousLinearMap.id ℝ (Space d)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (Real.sin (-t))).const_add (Real.cos (-t) • x)
  change ‖fderiv ℝ (G.f ∘ F) y‖ ≤ _
  rw [(hf.hasFDerivAt.comp y h).fderiv, mul_comm]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_smul, Real.sin_neg, norm_neg, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (ContinuousLinearMap.norm_id_le)

theorem Test.grad_integrable (G : Test d) :
    Integrable (fun x => ‖fderiv ℝ G.f x‖) (gaussian d) :=
  (integrable_const (G.K:ℝ)).mono' (measurable_fderiv ℝ G.f).norm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [norm_norm]; exact G.fd_le x)

def cross (G H : Test d) (t : ℝ) (z : Pair d) :=
  ‖fderiv ℝ G.f (arc (-t) z)‖ * ‖fderiv ℝ H.f z.1‖

theorem cross_integrable (G H : Test d) (t : ℝ) : Integrable (cross G H t) (pairLaw d) := by
  have hm : Measurable (cross G H t) :=
    (((measurable_fderiv ℝ G.f).comp (arc_continuous _).measurable).norm).mul
      (((measurable_fderiv ℝ H.f).comp measurable_fst).norm)
  refine (integrable_const ((G.K:ℝ)*H.K)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [cross, norm_mul, norm_norm, norm_norm]
  exact mul_le_mul (G.fd_le _) (H.fd_le _) (norm_nonneg _) G.K.coe_nonneg

theorem fixed_deriv_estimate (G H : Test d) {x : Space d} {t : ℝ} (ht : 0 ≤ Real.sin t)
    (hf : ∀ᵐ y ∂gaussian d, DifferentiableAt ℝ G.f (arc (-t) (x,y)))
    (hi : Integrable (fun y => cross G H t (x,y)) (gaussian d)) :
    -(∫ y, G (arc (-t) (x,y)) * fderiv ℝ H.f x y ∂gaussian d) ≤
      Real.sin t * ∫ y, cross G H t (x,y) ∂gaussian d := by
  have h := ibp_bound (shifted G t x) (-(fderiv ℝ H.f x))
  simp only [neg_apply, mul_neg, integral_neg, norm_neg] at h
  refine h.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((shifted G t x).grad_integrable.mul_const _)
    (hi.const_mul _) ?_
  filter_upwards [hf] with y hy
  rw [cross, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shifted_fd_le G ht hy) (norm_nonneg _)

theorem derivative_estimate (G H : Test d) {t : ℝ} (ht : 0 ≤ Real.sin t) :
    -(∫ z, G z.1 * fderiv ℝ H.f (arc t z) (velocity t z) ∂pairLaw d) ≤
      Real.sin t * ∫ z, cross G H t z ∂pairLaw d := by
  let b := fun z : Pair d => G (arc (-t) z) * fderiv ℝ H.f z.1 z.2
  have hm : Measurable b :=
    (G.measurable.comp (arc_continuous _).measurable).mul
      (eval_deriv_measurable H.f measurable_fst measurable_snd)
  have he : (fun z => G z.1 * fderiv ℝ H.f (arc t z) (velocity t z)) =
      b ∘ (fun z => (arc t z,velocity t z)) := by
    ext z
    simp [b,arc_inverse]
  have hi := (test_cov_deriv G H t).1
  rw [he, (rotation_law t).integrable_comp hm.aestronglyMeasurable] at hi
  have hi' := cross_integrable G H t
  rw [he, Function.comp_def, integral_rotation t hm, integral_prod _ hi, integral_prod _ hi',
    ← integral_neg, ← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_left.neg (hi'.integral_prod_left.const_mul _) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod ((arc_law (-t)).quasiMeasurePreserving.ae G.diff),
    hi'.prod_right_ae] with x hx hix
  exact fixed_deriv_estimate G H ht hx hix

/-- Interpolation between coincident and independent copies. A single bound for
the expected product of gradient norms gives a covariance estimate. -/
theorem covariance_estimate (G H : Test d) (C : ℝ)
    (hC : ∀ t ∈ Set.Ioo (0:ℝ) (π/2), (∫ z, cross G H t z ∂pairLaw d) ≤ C) :
    (∫ x, G x * H x ∂gaussian d) -
      (∫ x, G x ∂gaussian d) * (∫ x, H x ∂gaussian d) ≤ C := by
  let F := fun u => (∫ z, G z.1 * H (arc u z) ∂pairLaw d) - C * Real.cos u
  let D := fun u => (∫ z, G z.1 * fderiv ℝ H.f (arc u z) (velocity u z) ∂pairLaw d) -
    C * (-Real.sin u)
  have hd : ∀ u, HasDerivAt F (D u) u := fun u =>
    (test_cov_deriv G H u).2.sub ((Real.hasDerivAt_cos u).const_mul C)
  have hD : ∀ u ∈ interior (Set.Icc (0:ℝ) (π/2)), 0 ≤ D u := by
    rw [interior_Icc]
    intro u hu
    have hu' := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.1,hu.2])
    have h := (derivative_estimate G H hu').trans
      (mul_le_mul_of_nonneg_left (hC u hu) hu')
    unfold D
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f := F) (f' := D) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) hD
  have hπ : 0 ≤ π/2 := by positivity
  have h := hmono (Set.left_mem_Icc.mpr hπ) (Set.right_mem_Icc.mpr hπ) hπ
  simp only [F, arc, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_smul, one_smul, add_zero, zero_add, mul_one, mul_zero, sub_zero] at h
  rw [integral_fun_fst (fun x => G x * H x), probReal_univ, one_smul,
    integral_prod_mul G.f H.f] at h
  linarith

end Interpolation
end GaussianTilts
