module

public import GaussianTilts.Additional
public import GaussianTilts.LocalRows

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

/-! Gaussian integration of a Lipschitz function on a product Hilbert space. -/

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {f : H → ℝ} {L : ℝ≥0}

theorem lipschitz_integrable (hf : LipschitzWith L f) :
    Integrable f (stdGaussian H) := by
  let B := (stdOrthonormalBasis ℝ H).repr
  have h : IsInput L (f ∘ B.symm) := by
    simpa [IsInput] using hf.comp B.symm.isometry.lipschitzWith
  rw [← stdGaussian_map B.symm, integrable_map_measure hf.continuous.aestronglyMeasurable
    B.symm.continuous.aemeasurable]
  exact h.integrable

theorem lipschitz_exp_integrable (hf : LipschitzWith L f) (t : ℝ) :
    Integrable (fun x => exp (t * f x)) (stdGaussian H) := by
  let B := (stdOrthonormalBasis ℝ H).repr
  have h : IsInput L (f ∘ B.symm) := by
    simpa [IsInput] using hf.comp B.symm.isometry.lipschitzWith
  rw [← stdGaussian_map B.symm, integrable_map_measure
    (show Continuous (fun x => exp (t * f x)) by have := hf.continuous; fun_prop).aestronglyMeasurable
    B.symm.continuous.aemeasurable]
  exact (h.const_mul t).integrable_exp

theorem lipschitz_exp_bound (hf : LipschitzWith L f) (t : ℝ) :
    (∫ x, exp (t * f x) ∂stdGaussian H) ≤
      exp (t * (∫ x, f x ∂stdGaussian H) + (L:ℝ)^2*t^2/2) := by
  let B := (stdOrthonormalBasis ℝ H).repr
  have h : IsInput L (f ∘ B.symm) := by
    simpa [IsInput] using hf.comp B.symm.isometry.lipschitzWith
  rw [← stdGaussian_map B.symm, integral_map B.symm.continuous.aemeasurable
    (show Continuous (fun x => exp (t * f x)) by have := hf.continuous; fun_prop).aestronglyMeasurable,
    integral_map B.symm.continuous.aemeasurable hf.continuous.aestronglyMeasurable]
  exact (log_le_iff_le_exp (mgf_pos (h.const_mul t).integrable_exp)).mp
    (gaussian_cgf_upper L.coe_nonneg h t)

end Hilbert

section Finite
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {F : ι → Ω → ℝ}

theorem integrable_expect (h : ∀ i, Integrable (F i) μ) :
    Integrable (fun x => 𝔼 i, F i x) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ (fun i _ => h i)).div_const _

theorem integral_expect (h : ∀ i, Integrable (F i) μ) :
    (∫ x, 𝔼 i, F i x ∂μ) = 𝔼 i, ∫ x, F i x ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => h i)]

end Finite

end GaussianTilts.Paper.Balanced
