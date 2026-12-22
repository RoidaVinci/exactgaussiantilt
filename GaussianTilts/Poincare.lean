module

public import GaussianTilts.Covariance

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Interpolation
variable {d : ℕ}

theorem test_poincare (G : Test d) :
    Var[G.f; gaussian d] ≤ ∫ x, ‖fderiv ℝ G.f x‖ ^ 2 ∂gaussian d := by
  have hI : Integrable (fun x => ‖fderiv ℝ G.f x‖ ^ 2) (gaussian d) := by
    refine (integrable_const ((G.K:ℝ)^2)).mono'
      ((measurable_fderiv ℝ G.f).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.fd_le x) _
  have h2 : MemLp G.f 2 (gaussian d) := by
    rw [memLp_two_iff_integrable_sq G.measurable.aestronglyMeasurable]
    simpa only [sq,id_eq] using G.integrable_mul measurable_id G.int
  rw [variance_eq_sub h2]
  simp only [Pi.pow_apply, sq (∫ x, G.f x ∂gaussian d), sq (G.f _)]
  refine covariance_estimate G G _ (fun t _ => ?_)
  have hm := (arc_law (-t)).integrable_comp_of_integrable hI
  have hn := hI.comp_fst (gaussian d)
  have hs := integral_mono ((cross_integrable G G t).const_mul 2) (hm.add hn)
    (fun z => show 2 * cross G G t z ≤
      ‖fderiv ℝ G.f (arc (-t) z)‖^2 + ‖fderiv ℝ G.f z.1‖^2 by
      unfold cross
      nlinarith [sq_nonneg (‖fderiv ℝ G.f (arc (-t) z)‖ - ‖fderiv ℝ G.f z.1‖)])
  rw [integral_const_mul, integral_add' hm hn, Function.comp_def,
    integral_arc (-t) ((measurable_fderiv ℝ G.f).norm.pow_const 2),
    integral_fun_fst (fun x => ‖fderiv ℝ G.f x‖^2), probReal_univ, one_smul] at hs
  linarith

end Interpolation

/-- Standard Gaussian Poincaré inequality, with constant one. -/
theorem gaussian_poincare {d : ℕ} {g : Space d → ℝ} (hg : ContDiff ℝ 1 g)
    (hb : ∃ K : ℝ, ∀ x, |g x| ≤ K ∧ ‖fderiv ℝ g x‖ ≤ K) :
    Var[g; gaussian d] ≤ ∫ x, ‖fderiv ℝ g x‖^2 ∂gaussian d := by
  obtain ⟨K,hK⟩ := hb
  have hk := (abs_nonneg _).trans (hK 0).1
  have hl : LipschitzWith K.toNNReal g := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero)
    intro x
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal K hk] using (hK x).2)
  exact Interpolation.test_poincare ⟨g,K.toNNReal,K,hl,fun x => (hK x).1⟩

namespace Interpolation
variable {d : ℕ}

theorem exp_diff_upper (x y : ℝ) :
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith

theorem exp_dist {x y b : ℝ} (hx : x ≤ b) (hy : y ≤ b) :
    dist (Real.exp x) (Real.exp y) ≤ Real.exp b * dist x y := by
  rw [Real.dist_eq, Real.dist_eq]
  have hstep (u v : ℝ) (hu : u ≤ b) :
      Real.exp u - Real.exp v ≤ Real.exp b * |u-v| :=
    (exp_diff_upper _ _).trans <| (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (abs_nonneg _))
  exact abs_le.mpr ⟨by linarith [
    (show Real.exp y - Real.exp x ≤ Real.exp b * |x-y| by
      rw [abs_sub_comm]; exact hstep _ _ hy)], hstep _ _ hx⟩

def Test.expTest (H : Test d) (s : ℝ) : Test d where
  f x := Real.exp (s * H x)
  A := Real.exp (|s| * H.A)
  K := (Real.exp (|s| * H.A) * |s| * (H.K:ℝ)).toNNReal
  bound x := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans <| (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (H.bound x) (abs_nonneg _))
  lip := by
    have hb (x) : s * H x ≤ |s| * H.A :=
      (le_abs_self _).trans <| (abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (H.bound x) (abs_nonneg _))
    refine LipschitzWith.of_dist_le_mul fun x y => (exp_dist (hb x) (hb y)).trans ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← mul_sub, abs_mul,
      ← Real.dist_eq, mul_assoc, mul_assoc]
    gcongr
    exact H.lip.dist_le_mul _ _

theorem expTest_fd_le (H : Test d) {s : ℝ} (hs : 0 ≤ s)
    {x : Space d} (hx : DifferentiableAt ℝ H.f x) :
    ‖fderiv ℝ (H.expTest s).f x‖ ≤ Real.exp (s * H x) * s * H.K := by
  change ‖fderiv ℝ (fun y => Real.exp (s * H y)) x‖ ≤ _
  rw [((hx.hasFDerivAt.const_mul s).exp).fderiv, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_pos (Real.exp_pos _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.fd_le _) (by positivity)

theorem weighted_cov (H : Test d) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, Real.exp (s * H x) * H x ∂gaussian d) -
      (∫ x, Real.exp (s * H x) ∂gaussian d) * (∫ x, H x ∂gaussian d) ≤
      (∫ x, Real.exp (s * H x) ∂gaussian d) * (s * (H.K:ℝ)^2) := by
  refine covariance_estimate (H.expTest s) H _ fun t _ => ?_
  have he := (H.expTest s).int
  have h' := (arc_law (-t)).integrable_comp_of_integrable he
  rw [← integral_arc (-t) (F := fun x => Real.exp (s*H x)) (H.expTest s).measurable,
    ← integral_mul_const]
  refine integral_mono_ae (cross_integrable _ _ _) (h'.mul_const _) ?_
  filter_upwards [(arc_law (-t)).quasiMeasurePreserving.ae H.diff] with z hz
  exact (mul_le_mul (expTest_fd_le H hs hz) (H.fd_le z.1) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

end Interpolation
end GaussianTilts
