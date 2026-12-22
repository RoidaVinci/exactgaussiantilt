module

public import GaussianTilts.TransportBarrier

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! A matching one-dimensional lower bound for the Poincaré constant.
The test is constant on two sets of mass at least 1/4, and its gradient
is supported on a band of width 1/L. -/

variable {L : ℝ}

theorem plateau_lower {μ : Measure (Space 1)} [IsFiniteMeasure μ] (g : Space 1 → ℝ)
    {s : Set (Space 1)} (hs : MeasurableSet s) {c : ℝ} (hc : ∀ x ∈ s, g x = c)
    (a : ℝ) (hi : Integrable (fun x => (g x-a)^2) μ) :
    μ.real s * (c-a)^2 ≤ ∫ x, (g x-a)^2 ∂μ := by
  have h : Integrable (s.indicator (fun _ => (c-a)^2)) μ :=
    (integrable_const _).indicator hs
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  refine integral_mono h hi ?_
  intro x
  by_cases hx : x ∈ s
  · simp [hx,hc x hx]
  · simp [hx,sq_nonneg]

theorem test_variance_lower (hL : 1 ≤ L) :
    1/8 ≤ Var[test L; mixture (linearTilt L) 0] := by
  have hi := linear_input hL
  have := hi.probability
  have ht := test_smooth_one L
  have hb := test_bounded hL
  let a := ∫ x, test L x ∂mixture (linearTilt L) 0
  have h₁ := hb.centered_integrable ht (gaussian 1) a
  have h₂ := hb.centered_integrable ht (target (linearTilt L)) a
  have hz := plateau_lower _ (coord_continuous.measurable measurableSet_Iic)
    (test_zero hL) a h₁
  have ho := plateau_lower _ (coord_continuous.measurable measurableSet_Ioi)
    (test_one hL) a h₂
  have hhalf : (gaussian 1).real (coord ⁻¹' Iic 0) = 1/2 :=
    (project_real axis_norm measurableSet_Iic).trans normal_half
  have hhalf' : (target (linearTilt L)).real (coord ⁻¹' Ioi L) = 1/2 := by
    rw [measureReal_def, ← Measure.map_apply coord_continuous.measurable measurableSet_Ioi,
      linear_push hL, ← measureReal_def, shifted_tail, sub_self, normal_half]
  rw [hhalf] at hz
  rw [hhalf'] at ho
  rw [variance_eq_integral ht.continuous.aemeasurable]
  change _ ≤ (∫ x, (test L x-a)^2 ∂mixture (linearTilt L) 0)
  rw [mixture_integral h₁ h₂, Real.exp_zero]
  nlinarith [sq_nonneg (a-1/2)]

def bandConstant := (Real.sqrt (2*π))⁻¹ * Real.exp (1/4)

theorem bandConstant_pos : 0 < bandConstant := by unfold bandConstant; positivity

theorem band_density (hL : 1 ≤ L) {m z : ℝ} (hm : m = 0 ∨ m = L) (hz : z ∈ band L) :
    gaussianPDFReal m 1 z ≤ bandConstant * Real.exp (-(L^2/8)) := by
  have hp : 0 < L := by linarith
  obtain ⟨h₁,h₂⟩ := hz
  field_simp at h₁ h₂
  have hsq : L^2/4 - 1/2 ≤ (z-m)^2 := by
    rcases hm with he|he <;> rw [he] <;> nlinarith [sq_nonneg (z-L/2)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, bandConstant]
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem band_measure (hL : 1 ≤ L) {m : ℝ} (hm : m = 0 ∨ m = L) :
    (gaussianReal m 1).real (band L) ≤ (1/L) * (bandConstant * Real.exp (-(L^2/8))) := by
  have hp : 0 < L := by linarith
  have hvol : volume.real (band L) = 1/L := by
    rw [band, Real.volume_real_Icc, show (L/2 + 1/(2*L)) - (L/2 - 1/(2*L)) = 1/L by ring,
      max_eq_left (by positivity)]
  rw [gaussian_real_density, ← hvol, ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on (integrable_gaussianPDFReal m 1).integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
  exact fun _ hz => band_density hL hm hz

theorem test_energy_component (hL : 1 ≤ L) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ z ∈ Icc (0:ℝ) 1, ‖fderiv ℝ Real.smoothTransition z‖ ≤ K)
    {μ : Measure (Space 1)} [IsFiniteMeasure μ] {m : ℝ}
    (hm : m = 0 ∨ m = L) (hμ : μ.map coord = gaussianReal m 1) :
    (∫ x, energy (test L) x ∂μ) ≤ K^2 * bandConstant * (L * Real.exp (-(L^2/8))) := by
  have hp : 0 < L := by linarith
  let E := coord ⁻¹' band L
  have hs : MeasurableSet E := coord_continuous.measurable measurableSet_Icc
  have hc : μ.real E ≤ (1/L) * (bandConstant * Real.exp (-(L^2/8))) := by
    rw [measureReal_def, ← Measure.map_apply coord_continuous.measurable (show MeasurableSet (band L) from measurableSet_Icc),
      hμ, ← measureReal_def]
    exact band_measure hL hm
  calc
    _ ≤ ∫ x, E.indicator (fun _ => (K*L)^2) x ∂μ := by
      refine integral_mono (energy_integrable (test_smooth_one L) (test_bounded hL) _)
        ((integrable_const _).indicator hs) ?_
      intro x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (test_derivative_bound hL hk hK x) 2
      · rw [indicator_of_notMem hx, test_energy_zero hL x hx]
    _ = μ.real E * (K*L)^2 := by rw [integral_indicator_const _ hs, smul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (sq_nonneg (K*L))).trans_eq (by field_simp)

theorem test_energy_upper (hL : 1 ≤ L) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ z ∈ Icc (0:ℝ) 1, ‖fderiv ℝ Real.smoothTransition z‖ ≤ K) :
    (∫ x, energy (test L) x ∂mixture (linearTilt L) 0) ≤
      K^2 * bandConstant * (L * Real.exp (-(L^2/8))) := by
  have := (linear_input hL).probability
  have h₁ := test_energy_component hL hk hK (Or.inl rfl) coord_law
  have h₂ := test_energy_component hL hk hK (Or.inr rfl) (linear_push hL)
  rw [mixture_integral (energy_integrable (test_smooth_one L) (test_bounded hL) _)
    (energy_integrable (test_smooth_one L) (test_bounded hL) _), Real.exp_zero]
  linarith

/-- A constant valid even just on smooth bounded tests with bounded gradient. -/
def PoincareBound {d : ℕ} (μ : Measure (Space d)) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ g : Space d → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) g → testBound g →
    Var[g; μ] ≤ D * ∫ x, ‖fderiv ℝ g x‖^2 ∂μ

/-- Theorem 12, sharpness in dimension one. -/
theorem mixture_sharp :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∃ f : Space 1 → ℝ, IsInput L f ∧
      ∀ D : ℝ, PoincareBound (mixture f 0) D → c * gapScale L ≤ D := by
  obtain ⟨K,hk,hK⟩ := transition_bound
  have hp : 0 < K := by linarith
  have hc := mul_pos (sq_pos_of_pos hp) bandConstant_pos
  refine ⟨(1/8)/(K^2*bandConstant), by positivity, fun L hL =>
    ⟨linearTilt L, linear_input hL, fun D hD => ?_⟩⟩
  have h := (test_variance_lower hL).trans (hD.2 _ (test_smooth L) (test_bounded hL))
  have he := h.trans (mul_le_mul_of_nonneg_left (test_energy_upper hL hk hK) hD.1)
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  refine (mul_le_mul_of_nonneg_right he (gapScale_positive hL).le).trans_eq ?_
  have hl : 0 < L := by linarith
  rw [gapScale, Real.exp_neg]
  field_simp

end GaussianTilts.Transport
