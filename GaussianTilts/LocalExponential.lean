module

public import GaussianTilts.Concentration
public import GaussianTilts.LocalSmooth
public import GaussianTilts.LocalHilbert

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Exact Gaussian square integrals and the corresponding sharp comparison for
a subgaussian scalar. -/

section GaussianSquare
variable {s : ℝ}
def varianceParam (s : ℝ) := ((1-s)⁻¹).toNNReal

theorem varianceParam_coe (hs : s < 1) : (varianceParam s : ℝ) = (1-s)⁻¹ := by
  unfold varianceParam
  exact Real.coe_toNNReal _ (inv_nonneg.mpr (sub_nonneg.mpr hs.le))

theorem varianceParam_ne_zero (hs : s < 1) : varianceParam s ≠ 0 := by
  intro hz
  have h := varianceParam_coe hs
  rw [hz, NNReal.coe_zero] at h
  exact (inv_ne_zero (sub_pos.mpr hs).ne') h.symm

theorem square_density (hs : s < 1) (z : ℝ) :
    Real.exp (s*z^2/2) * gaussianPDFReal 0 1 z =
      (Real.sqrt (1-s))⁻¹ * gaussianPDFReal 0 (varianceParam s) z := by
  have h : 0 < 1-s := sub_pos.mpr hs
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, varianceParam_coe hs,
    Real.sqrt_mul (show 0 ≤ 2*π by positivity), Real.sqrt_inv]
  rw [mul_left_comm, ← Real.exp_add]
  have he : s*z^2/2 + -(z^2)/2 = -(z^2)/(2*(1-s)⁻¹) := by
    field_simp
    ring
  rw [he]
  field_simp

theorem gaussian_square_integrable (hs : s < 1) :
    Integrable (fun z => Real.exp (s*z^2/2)) seedLaw := by
  rw [seedLaw, gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF _ _) (Eventually.of_forall (fun _ => gaussianPDF_lt_top))]
  simp only [toReal_gaussianPDF, square_density hs]
  exact (integrable_gaussianPDFReal _ _).const_mul _

theorem gaussian_square_integral (hs : s < 1) :
    (∫ z, Real.exp (s*z^2/2) ∂seedLaw) = (Real.sqrt (1-s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, mul_comm (gaussianPDFReal _ _ _) (Real.exp _), square_density hs]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (varianceParam_ne_zero hs), mul_one]

theorem gaussian_linear_integral (t : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t*z)) ∂seedLaw) = ENNReal.ofReal (Real.exp (t^2/2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
    (Eventually.of_forall fun z => (Real.exp_pos _).le)]
  change ENNReal.ofReal (mgf (fun z => z) seedLaw t) = _
  rw [mgf_fun_id_gaussianReal]
  simp

end GaussianSquare

section Subgaussian
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {s : ℝ}

theorem subgaussian_square_bound (hm : Measurable X) (hx : HasSubgaussianMGF X 1 μ)
    (hs : 0 ≤ s) (hs' : s < 1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (s*(X x)^2/2)) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (1-s))⁻¹ := by
  have hf : Measurable (fun p : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (Real.sqrt s * X p.1 * p.2))) := by fun_prop
  calc
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp (Real.sqrt s * X x * z)) ∂seedLaw ∂μ := by
      simp_rw [gaussian_linear_integral, mul_pow, Real.sq_sqrt hs]
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (Real.exp (Real.sqrt s * X x * z)) ∂μ ∂seedLaw :=
      lintegral_lintegral_swap hf.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (s*z^2/2)) ∂seedLaw := by
      refine lintegral_mono (fun z => ?_)
      dsimp only
      simp_rw [mul_right_comm (Real.sqrt s) _ z]
      rw [← ofReal_integral_eq_lintegral_ofReal (hx.integrable_exp_mul _)
        (Eventually.of_forall fun x => (Real.exp_pos _).le)]
      apply ENNReal.ofReal_mono
      simpa only [NNReal.coe_one, one_mul, mul_pow, Real.sq_sqrt hs, mgf] using
        hx.mgf_le (Real.sqrt s * z)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (gaussian_square_integrable hs')
        (Eventually.of_forall fun z => (Real.exp_pos _).le), gaussian_square_integral hs']

theorem subgaussian_square_integrable (hm : Measurable X) (hx : HasSubgaussianMGF X 1 μ)
    (hs : 0 ≤ s) (hs' : s < 1) :
    Integrable (fun x => Real.exp (s*(X x)^2/2)) μ := by
  refine ⟨(show Measurable (fun x => Real.exp (s*X x^2/2)) by fun_prop).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr ?_⟩
  exact lt_of_le_of_lt (subgaussian_square_bound hm hx hs hs') ENNReal.ofReal_lt_top

theorem subgaussian_square_integral (hm : Measurable X) (hx : HasSubgaussianMGF X 1 μ)
    (hs : 0 ≤ s) (hs' : s < 1) :
    (∫ x, Real.exp (s*(X x)^2/2) ∂μ) ≤ (Real.sqrt (1-s))⁻¹ := by
  have hh := subgaussian_square_bound hm hx hs hs'
  rw [← ofReal_integral_eq_lintegral_ofReal (subgaussian_square_integrable hm hx hs hs')
    (Eventually.of_forall fun x => (Real.exp_pos _).le)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

theorem subgaussian_second (hm : Measurable X) (hx : HasSubgaussianMGF X 1 μ) :
    (∫ x, X x^2 ∂μ) ≤ 1 := by
  have hi : MemLp X 2 μ := by simpa using hx.memLp 2
  have h (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      (∫ x, X x^2 ∂μ) ≤ 1/(1-s) := by
    have hsp := sub_pos.mpr hs'
    have he := subgaussian_square_integrable hm hx hs.le hs'
    have hbound := (mean_le_log_moment ((hi.integrable_sq.const_mul s).div_const 2) he).trans
      (Real.log_le_log (integral_exp_pos he) (subgaussian_square_integral hm hx hs.le hs'))
    rw [integral_div, integral_const_mul, Real.log_inv, Real.log_sqrt hsp.le] at hbound
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsp)
    rw [Real.log_inv] at hlog
    rw [le_div_iff₀ hsp]
    have haux : s * (∫ x, X x^2 ∂μ) ≤ (1-s)⁻¹ - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right haux hsp.le
    rw [sub_mul, inv_mul_cancel₀ hsp.ne'] at hmul
    apply le_of_mul_le_mul_left _ hs
    linarith
  have ht : Tendsto (fun s : ℝ => 1/(1-s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℝ => 1/(1-s)) 0 := by fun_prop (disch := norm_num)
    simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s h₁ h₂
  exact h s h₁ h₂

end Subgaussian

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : E → ℝ}

theorem gaussian_subgaussian_hilbert (h : LipschitzWith 1 H) :
    HasSubgaussianMGF (fun x => H x - ∫ y, H y ∂stdGaussian E) 1 (stdGaussian E) := by
  let B := (stdOrthonormalBasis ℝ E).repr
  have hH : IsInput 1 (H ∘ B.symm) := by
    unfold IsInput
    simpa using h.comp B.symm.isometry.lipschitzWith
  have hmg := gaussian_subgaussian_one hH
  have he : (∫ x, H x ∂stdGaussian E) =
      ∫ z, (H ∘ B.symm) z ∂gaussian (Module.finrank ℝ E) := by
    rw [← stdGaussian_map B.symm, integral_map B.symm.continuous.aemeasurable
      h.continuous.aestronglyMeasurable]
    rfl
  rw [he]
  have hm := (gaussian_subgaussian_one hH)
  rw [gaussian, ← stdGaussian_map B] at hm
  have hmp := HasSubgaussianMGF.of_map B.continuous.aemeasurable hm
  simp only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply, stdGaussian_map] at hmp
  exact hmp

end Hilbert

end GaussianTilts.Local
