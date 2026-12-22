module

public import GaussianTilts.PilotConvolution

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Bessel's inequality for the Gaussian linear coordinates, and the
pointwise variance bound for the gradient of the noisy channel. -/
open Interpolation Transport

section variance
variable {X : Type*} [MeasurableSpace X] {v : X → ℝ} {μ : Measure X}

theorem BM.mem_two (hv : BM v) (μ : Measure X) [IsFiniteMeasure μ] : MemLp v 2 μ :=
  (memLp_two_iff_integrable_sq hv.meas.aestronglyMeasurable).mpr (hv.sq.int μ)

theorem BM.variance [IsProbabilityMeasure μ] (hv : BM v) :
    Var[v; μ] = (∫ x, (v x)^2 ∂μ) - (∫ x, v x ∂μ)^2 :=
  variance_eq_sub (hv.mem_two μ)

theorem BM.mean_sq [IsProbabilityMeasure μ] (hv : BM v) :
    (∫ x, v x ∂μ)^2 ≤ ∫ x, (v x)^2 ∂μ :=
  sub_nonneg.mp (hv.variance (μ := μ) ▸ variance_nonneg v μ)

end variance

variable {d : ℕ} {L : ℝ} {v : Space d → ℝ}

/-- Orthogonal projection onto all linear coordinates, done in one step by
the Riesz vector of the derivative. -/
theorem smooth_grad_le (hv : BM v) :
    ‖fderiv ℝ (smooth v) 0‖^2 ≤
      (∫ z, (v z)^2 ∂gaussian d) - (∫ z, v z ∂gaussian d)^2 := by
  let J := fderiv ℝ (smooth v) 0
  let m := ∫ z, v z ∂gaussian d
  let u := (InnerProductSpace.toDual ℝ (Space d)).symm J
  have hu : InnerProductSpace.toDual ℝ (Space d) u = J :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have hJ : ∀ z, J z = ⟪u,z⟫ := by
    intro z
    exact congrArg (fun T : Space d →L[ℝ] ℝ => T z) hu.symm
  have hV := hv.sub (bm_const m)
  have h1 := IsGaussian.integrable_dual (gaussian d) J
  have h2 := (IsGaussian.memLp_dual (gaussian d) J 2 (by norm_num)).integrable_sq
  have hc : (∫ z, J z * v z ∂gaussian d) = ‖J‖ ^ 2 := by
    calc
      _ = J u := by
        rw [show J u = ∫ z, v z * ⟪z,u⟫ ∂gaussian d from smooth_derivative_zero hv u]
        simp_rw [hJ, real_inner_comm u _, mul_comm (v _) _]
      _ = ‖J‖ ^ 2 := by
        rw [hJ, real_inner_self_eq_norm_sq]
        exact congrArg (fun t : ℝ => t^2) (LinearIsometryEquiv.norm_map _ J)
  have hd : (∫ z, J z * (v z - m) ∂gaussian d) = ‖J‖^2 := by
    simp_rw [mul_sub]
    rw [integral_sub (hv.int_mul h1) (h1.mul_const _), hc,
      integral_mul_const, integral_strongDual_stdGaussian, zero_mul, sub_zero]
  have hle := integral_mono ((hV.int_mul h1).const_mul (2:ℝ))
    (h2.add (hV.sq.int _))
    (fun z => by
      dsimp
      nlinarith [sq_nonneg (J z - (v z - m))])
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul, hd, integral_add h2 (hV.sq.int _), functional_second] at hle
  rw [← hv.variance, variance_eq_integral hv.meas.aemeasurable]
  change ‖J‖^2 ≤ ∫ z, (v z - m)^2 ∂gaussian d
  linarith

theorem noise_as_smooth (L : ℝ) (x : Space d) (v : Space d → ℝ) :
    noise L v = (smooth (fun z => v (observation L x z))) ∘ (fun t => L • (t-x)) := by
  funext t
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [observation, arc, angle_cos]
  congr 1
  module

theorem noise_contDiff (hv : BM v) (L : ℝ) : ContDiff ℝ 1 (noise L v) := by
  rw [noise_as_smooth L 0]
  exact (smooth_contDiff (hv.comp (by unfold observation; fun_prop))).comp (by fun_prop)

theorem noise_grad_eq (hv : BM v) (L : ℝ) (x : Space d) :
    fderiv ℝ (noise L v) x =
      L • fderiv ℝ (smooth fun z => v (observation L x z)) 0 := by
  let u := fun z => v (observation L x z)
  have hu : BM u := hv.comp (by unfold observation; fun_prop)
  have h : HasFDerivAt (fun t => L • (t-x)) (L • ContinuousLinearMap.id ℝ _) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x).const_smul L
  have h' := (smooth_contDiff hu).differentiable (by norm_num)
  rw [noise_as_smooth L x, ((h' _).hasFDerivAt.comp _ h).fderiv]
  ext z
  simp [u]

theorem noise_grad_le (hv : BM v) (L : ℝ) (x : Space d) :
    ‖fderiv ℝ (noise L v) x‖ ^ 2 ≤
      L ^ 2 * (noise L (fun y => v y ^ 2) x - (noise L v x)^2) := by
  rw [noise_grad_eq hv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left (smooth_grad_le (hv.comp (by unfold observation; fun_prop)))
    (sq_nonneg _)

theorem noise_testBound (hv : BM v) (L : ℝ) : testBound (noise L v) := by
  obtain ⟨C,hC⟩ := hv.bound
  have hCp := (abs_nonneg _).trans (hC 0)
  refine ⟨max C (|L| * C), fun x => ⟨?_,?_⟩⟩
  · exact (abs_int_le (hv.comp (by unfold observation; fun_prop)) (fun _ => hC _)).trans
      (le_max_left _ _)
  · have hx : noise L (fun y => v y^2) x ≤ C^2 := by
      refine (le_abs_self _).trans (abs_int_le (hv.sq.comp (by unfold observation; fun_prop)) ?_)
      intro z
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) _
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (show 0 ≤ |L| * C by positivity)).mp ?_)
      (le_max_right _ _)
    rw [mul_pow, sq_abs]
    exact (noise_grad_le hv _ _).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (sq_nonneg _)).trans hx) (sq_nonneg _))

end GaussianTilts.Pilot
