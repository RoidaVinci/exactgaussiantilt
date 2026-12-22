module

public import GaussianTilts.TransportGap
public import GaussianTilts.Normal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! The one-dimensional example is embedded in the paper's Euclidean space.
The witness is smooth, so no approximation argument is required. -/

def axis : Space 1 := EuclideanSpace.single 0 (1:ℝ)

theorem axis_norm : ‖axis‖ = 1 := by simp [axis]

def coord := project axis

theorem coord_continuous : Continuous coord := project_continuous _

theorem coord_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n coord :=
  (InnerProductSpace.toDual ℝ (Space 1) axis).contDiff

theorem coord_law : (gaussian 1).map coord = seedLaw := project_map axis_norm

def linearTilt (L : ℝ) (x : Space 1) := L * coord x

variable {L : ℝ}

theorem linear_input (hL : 1 ≤ L) : IsInput L (linearTilt L) := by
  have hp : 0 ≤ L := by linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [linearTilt, linearTilt, Real.coe_toNNReal _ hp, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  simpa [Real.dist_eq, axis_norm, coord] using (project_lipschitz axis).dist_le_mul x y

theorem linear_logZ (L : ℝ) : logZ (linearTilt L) = L^2/2 := by
  have h : (∫ x, Real.exp (linearTilt L x) ∂gaussian 1) = Real.exp (L^2/2) := by
    simpa [mgf, linearTilt] using mgf_gaussianReal
      (show HasLaw coord seedLaw (gaussian 1) from ⟨coord_continuous.measurable.aemeasurable,coord_law⟩) L
  rw [logZ, h, Real.log_exp]

theorem logPdf_shift (L z : ℝ) :
    density (logPdf z + (L*z - L^2/2)) = gaussianPDF L 1 z := by
  rw [density, logPdf, show -Real.log (Real.sqrt (2*π))-z^2/2+(L*z-L^2/2) =
    -Real.log (Real.sqrt (2*π)) + (-(z-L)^2/2) from by ring, Real.exp_add, Real.exp_neg,
    Real.exp_log (by positivity)]
  simp [gaussianPDF, gaussianPDFReal]

theorem linear_push (hL : 1 ≤ L) :
    (target (linearTilt L)).map coord = gaussianReal L 1 := by
  let q := fun z : ℝ => L*z - L^2/2
  have hq : Measurable q := by unfold q; fun_prop
  have h : reweight seedLaw q = gaussianReal L 1 := by
    rw [second_as_weight hq, reweight, gaussianReal_of_var_ne_zero _ one_ne_zero]
    congr 1
    funext z
    exact logPdf_shift _ _
  have hc : centered (linearTilt L) = q ∘ coord := by
    funext z
    simp [q,linearTilt,centered,linear_logZ]
  rw [target_eq_reweight (linear_input hL).integrable_exp, hc, ← h]
  ext s hs
  rw [Measure.map_apply coord_continuous.measurable hs, reweight, reweight,
    withDensity_apply _ (coord_continuous.measurable hs), withDensity_apply _ hs,
    ← coord_law, setLIntegral_map hs (density_measurable.comp hq) coord_continuous.measurable]
  rfl

theorem normal_half : Phi 0 = 1/2 := by
  have he : tail 0 = Phi 0 := by simpa [tail,seedLaw] using shifted_tail 0 0
  rw [tail_eq] at he
  linarith

def phase (L : ℝ) (x : Space 1) := L*(coord x-L/2) + 1/2
def test (L : ℝ) := Real.smoothTransition ∘ phase L

theorem phase_contDiff (L : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (phase L) := by
  have h := coord_contDiff (n := n)
  unfold phase
  fun_prop

theorem phase_lipschitz (hL : 1 ≤ L) : IsInput L (phase L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := LipschitzWith.dist_le_mul (linear_input hL) x y
  rw [Real.dist_eq, linearTilt, linearTilt] at h
  rw [Real.dist_eq, phase, phase, show L * (coord x-L/2) + 1/2 - (L * (coord y-L/2) + 1/2)
    = L*coord x-L*coord y from by ring]
  exact h

theorem test_smooth (L : ℝ) {n : ℕ∞} : ContDiff ℝ (↑n) (test L) :=
  Real.smoothTransition.contDiff.comp (phase_contDiff L)

theorem test_smooth_one (L : ℝ) : ContDiff ℝ 1 (test L) := test_smooth (n := 1) _

theorem test_zero (hL : 1 ≤ L) (x : Space 1) (hx : coord x ≤ 0) : test L x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  unfold phase
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ L) hx]

theorem test_one (hL : 1 ≤ L) (x : Space 1) (hx : L < coord x) : test L x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold phase
  nlinarith [mul_nonneg (by linarith : 0 ≤ L) (sub_nonneg.mpr hx.le)]

def band (L : ℝ) := Icc (L/2 - 1/(2*L)) (L/2 + 1/(2*L))

theorem test_energy_zero (hL : 1 ≤ L) (x : Space 1) (hx : coord x ∉ band L) :
    energy (test L) x = 0 := by
  have hp : 0 < L := by linarith
  have hconst : ∃ c, test L =ᶠ[𝓝 x] Function.const (Space 1) c := by
    by_cases h : coord x < L/2 - 1/(2*L)
    · refine ⟨0,?_⟩
      filter_upwards [coord_continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
      apply Real.smoothTransition.zero_of_nonpos
      change coord y < _ at hy
      field_simp at hy
      unfold phase
      linarith
    · have h' : L/2 + 1/(2*L) < coord x := lt_of_not_ge fun e => hx ⟨le_of_not_gt h,e⟩
      refine ⟨1,?_⟩
      filter_upwards [coord_continuous.continuousAt.eventually (lt_mem_nhds h')] with y hy
      apply Real.smoothTransition.one_of_one_le
      change _ < coord y at hy
      field_simp at hy
      unfold phase
      linarith
  obtain ⟨c,hc⟩ := hconst
  rw [energy, hc.fderiv_eq, fderiv_const]
  simp

theorem transition_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ Icc (0:ℝ) 1,
    ‖fderiv ℝ Real.smoothTransition z‖ ≤ K := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_fderiv one_ne_zero).continuousOn
  exact ⟨max 1 K, le_max_left _ _, fun x hx => (hK x hx).trans (le_max_right _ _)⟩

theorem test_derivative_bound (hL : 1 ≤ L) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ z ∈ Icc (0:ℝ) 1, ‖fderiv ℝ Real.smoothTransition z‖ ≤ K)
    (x : Space 1) : ‖fderiv ℝ (test L) x‖ ≤ K*L := by
  have hp : 0 < L := by linarith
  have hpk : 0 < K := by linarith
  by_cases hx : coord x ∈ band L
  · have hz : phase L x ∈ Icc (0:ℝ) 1 := by
      obtain ⟨h₁,h₂⟩ := hx
      field_simp at h₁ h₂
      unfold phase
      constructor <;> linarith
    have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
    rw [test, fderiv_comp x ((hs.differentiable one_ne_zero) _)
      (((phase_contDiff L (n := 1)).differentiable one_ne_zero) _)]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_mul (hK _ hz) ((norm_fderiv_le_of_lipschitz ℝ (phase_lipschitz hL)).trans_eq
      (Real.coe_toNNReal _ hp.le)) (norm_nonneg _) hpk.le
  · have h := test_energy_zero hL x hx
    unfold energy at h
    rw [show ‖fderiv ℝ (test L) x‖ = 0 from sq_eq_zero_iff.mp h]
    positivity

theorem test_bounded (hL : 1 ≤ L) : testBound (test L) := by
  obtain ⟨K,hk,hK⟩ := transition_bound
  refine ⟨K*L, fun x => ⟨?_, test_derivative_bound hL hk hK x⟩⟩
  rw [test, Function.comp_apply, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (Real.smoothTransition.le_one _).trans (one_le_mul_of_one_le_of_one_le hk hL)

end GaussianTilts.Transport
