module

public import GaussianTilts.PilotTranslation
public import GaussianTilts.PilotModel
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Differentiation of the Gaussian smoothing of an arbitrary bounded
measurable observable. Local domination is uniform throughout a norm ball. -/

variable {d : ℕ} {v : Space d → ℝ}

def smooth (v : Space d → ℝ) (x : Space d) := ∫ z, v (x+z) ∂gaussian d

def shiftIntegrand (v : Space d → ℝ) (x z : Space d) := Real.exp (shiftLog x z) * v z

def shiftDiff (v : Space d → ℝ) (x z : Space d) : Space d →L[ℝ] ℝ :=
  v z • Real.exp (shiftLog x z) • InnerProductSpace.toDual ℝ (Space d) (z-x)

theorem smooth_eq (hv : BM v) :
    smooth v = (fun x => ∫ z, shiftIntegrand v x z ∂gaussian d) :=
  funext fun x => translate_integral x hv.meas

theorem shift_hasFDerivAt (x z : Space d) :
    HasFDerivAt (fun t => shiftLog t z) (InnerProductSpace.toDual ℝ (Space d) (z-x)) x := by
  have hi : HasFDerivAt (fun t => ⟪t,z⟫) (InnerProductSpace.toDual ℝ (Space d) z) x := by
    simp_rw [real_inner_comm z _]
    exact (InnerProductSpace.toDual ℝ (Space d) z).hasFDerivAt
  unfold shiftLog
  simp_rw [div_eq_mul_inv]
  have h := hi.sub ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.mul_const (2 : ℝ)⁻¹)
  refine h.congr_fderiv ?_
  ext h
  simp

theorem shiftIntegrand_hasFDerivAt (v : Space d → ℝ) (x z : Space d) :
    HasFDerivAt (fun t => shiftIntegrand v t z) (shiftDiff v x z) x :=
  (shift_hasFDerivAt x z).exp.mul_const _

theorem shiftIntegrand_meas (hv : BM v) (x : Space d) :
    AEStronglyMeasurable (shiftIntegrand v x) (gaussian d) :=
  ((shiftLog_measurable x).exp.mul hv.meas).aestronglyMeasurable

theorem shiftDiff_meas (hv : BM v) (x : Space d) :
    AEStronglyMeasurable (shiftDiff v x) (gaussian d) := by
  refine (show Measurable (shiftDiff v x) from ?_).aestronglyMeasurable
  have := hv.meas
  unfold shiftDiff
  fun_prop

theorem shiftDiff_cont (v : Space d → ℝ) (x z : Space d) :
    ContinuousAt (fun t => shiftDiff v t z) x := by
  unfold shiftDiff shiftLog
  fun_prop

theorem linear_growth_exp_int (A B : ℝ) (hA : 0 ≤ A) :
    Integrable (fun z : Space d => Real.exp (A * ‖z‖ + B)) (gaussian d) := by
  have h : IsInput A (fun z : Space d => A * ‖z‖ + B) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg hA, Real.coe_toNNReal _ hA, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) hA
  exact h.integrable_exp

theorem local_domination (hv : BM v) (x : Space d) :
    ∃ b : Space d → ℝ, Integrable b (gaussian d) ∧
      ∀ t ∈ Metric.ball x 1, ∀ z, ‖shiftIntegrand v t z‖ ≤ b z ∧ ‖shiftDiff v t z‖ ≤ b z := by
  obtain ⟨C,hC⟩ := hv.bound
  have hCp := (abs_nonneg _).trans (hC 0)
  let A := 1+‖x‖
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨fun z => C * Real.exp ((A+1)*‖z‖ + A),
    (linear_growth_exp_int _ _ (by positivity)).const_mul _, ?_⟩
  intro t ht z
  have htx : ‖t‖ ≤ A := by
    have h := (Metric.mem_ball.mp ht).le
    rw [dist_eq_norm] at h
    unfold A
    linarith [le_trans (le_abs_self _) (abs_norm_sub_norm_le t x)]
  have he : shiftLog t z ≤ A * ‖z‖ := by
    unfold shiftLog
    exact (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right htx (norm_nonneg _))))
  constructor
  · rw [shiftIntegrand, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul (hC z) (Real.exp_le_exp.mpr (by linarith [norm_nonneg z]))
      (Real.exp_pos _).le hCp
  · rw [shiftDiff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), LinearIsometryEquiv.norm_map]
    have hd : ‖z-t‖ ≤ Real.exp (‖z‖+A) := by
      linarith [norm_sub_le z t, Real.add_one_le_exp (‖z‖+A)]
    refine mul_le_mul (hC z) ?_ (by positivity) hCp
    refine (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith

theorem shiftDiff_integrable (hv : BM v) (x : Space d) :
    Integrable (shiftDiff v x) (gaussian d) := by
  obtain ⟨b,hb,h⟩ := local_domination hv x
  exact hb.mono' (shiftDiff_meas hv x) (Eventually.of_forall fun z =>
    (h x (Metric.mem_ball_self zero_lt_one) z).2)

theorem smooth_hasFDerivAt (hv : BM v) (x : Space d) :
    HasFDerivAt (smooth v) (∫ z, shiftDiff v x z ∂gaussian d) x := by
  obtain ⟨b,hb,h⟩ := local_domination hv x
  rw [smooth_eq hv]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := shiftDiff v)
    (F := shiftIntegrand v) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall (shiftIntegrand_meas hv))
    (hb.mono' (shiftIntegrand_meas hv x) (Eventually.of_forall fun z =>
      (h x (Metric.mem_ball_self zero_lt_one) z).1))
    (shiftDiff_meas hv x)
    (Eventually.of_forall fun z t ht => (h t ht z).2) hb
    (Eventually.of_forall fun z t _ => shiftIntegrand_hasFDerivAt v t z)

theorem smooth_contDiff (hv : BM v) : ContDiff ℝ 1 (smooth v) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (smooth_hasFDerivAt hv x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (smooth v) = (fun x => ∫ z, shiftDiff v x z ∂gaussian d)
      from funext fun x => (smooth_hasFDerivAt hv x).fderiv, continuous_iff_continuousAt]
  intro x
  obtain ⟨b,hb,h⟩ := local_domination hv x
  refine continuousAt_of_dominated (F := shiftDiff v)
    (Eventually.of_forall (shiftDiff_meas hv)) ?_ hb
    (Eventually.of_forall (shiftDiff_cont v x))
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with t ht
  exact Eventually.of_forall fun z => (h t ht z).2

theorem smooth_derivative_zero (hv : BM v) (u : Space d) :
    fderiv ℝ (smooth v) 0 u = ∫ z, v z * ⟪z,u⟫ ∂gaussian d := by
  rw [(smooth_hasFDerivAt hv _).fderiv, ContinuousLinearMap.integral_apply
    (shiftDiff_integrable hv _)]
  simp [shiftDiff, shiftLog]

end GaussianTilts.Pilot
