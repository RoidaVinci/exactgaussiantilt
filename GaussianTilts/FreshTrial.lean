module

public import GaussianTilts.FreshProposal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Fresh

variable {d : ℕ} {K : Kernel (E d) ℝ} [IsMarkovKernel K]
  {f g : E d → ℝ} {ξ : ℝ} {Y : E d → unitInterval → ℝ}

abbrev uniforms := (volume : Measure unitInterval).prod (volume : Measure unitInterval)

theorem uniform_test {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (b : ℝ≥0∞) :
    (∫⁻ v : unitInterval, if (v : ℝ) ≤ p then b else 0) = ENNReal.ofReal p * b := by
  have he : (fun v : unitInterval => if (v : ℝ) ≤ p then b else 0) =
      (Set.Iic (⟨p,h⟩ : unitInterval)).indicator (fun _ => b) := by
    funext v
    by_cases hv : (v : ℝ) ≤ p
    · exact (ite_eq_left hv).trans (Set.indicator_of_mem
        (show v ∈ Set.Iic (⟨p,h⟩ : unitInterval) from hv) (fun _ => b)).symm
    · exact (ite_eq_right hv).trans (Set.indicator_of_notMem
        (show v ∉ Set.Iic (⟨p,h⟩ : unitInterval) from hv) (fun _ => b)).symm
  rw [he,lintegral_indicator measurableSet_Iic,lintegral_const,
    Measure.restrict_apply_univ,unitInterval.volume_Iic,mul_comm]

/-- Integrate the fresh reply and then the acceptance uniform. Their
joint success mass is the likelihood ratio, including the safety factor. -/
theorem fresh_test (h : Support K f ξ) (hξ : ξ ≤ 1)
    (hY : Measurable (Function.uncurry Y)) (hlaw : ∀ x, volume.map (Y x) = K x)
    (x : E d) (z : ℝ) (hz : |z-f x| ≤ 1) (b : ℝ≥0∞) :
    (∫⁻ u, if (u.2 : ℝ) ≤ Real.exp (Y x u.1 - z - 2) then b else 0 ∂uniforms) =
      ENNReal.ofReal (Real.exp (effective K x - z - 2)) * b := by
  have hm : Measurable (Y x) := hY.comp (measurable_const.prodMk measurable_id)
  have mp : MeasurePreserving (Y x) volume (K x) := ⟨hm,hlaw x⟩
  have ha : ∀ᵐ t ∂(volume : Measure unitInterval), Real.exp (Y x t - z - 2) ≤ 1 := by
    filter_upwards [mp.quasiMeasurePreserving.ae (h x)] with t ht
    rw [Real.exp_le_one_iff]
    linarith [(abs_le.mp ht).2, (abs_le.mp hz).1]
  have ht : Measurable (fun u : unitInterval × unitInterval =>
      if (u.2 : ℝ) ≤ Real.exp (Y x u.1 - z - 2) then b else 0) :=
    Measurable.ite (measurableSet_le measurable_snd.subtypeVal
      (((hm.comp measurable_fst).sub_const _).sub_const _).exp) measurable_const measurable_const
  rw [lintegral_prod _ ht.aemeasurable]
  calc
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (Y x t - z - 2)) * b := by
      refine lintegral_congr_ae ?_
      filter_upwards [ha] with t h'
      exact uniform_test ⟨(Real.exp_pos _).le,h'⟩ b
    _ = _ := by
      have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (y-z-2))) :=
        ((measurable_id.sub_const _).sub_const _).exp.ennreal_ofReal
      have hcmp : Measurable (fun t => ENNReal.ofReal (Real.exp (Y x t - z - 2))) := hmeas.comp hm
      rw [lintegral_mul_const _ hcmp]
      apply congrArg (· * b)
      rw [← lintegral_map hmeas hm, hlaw x]
      have hint : Integrable (fun y => Real.exp (y-z-2)) (K x) := by
        simp_rw [Real.exp_sub]
        exact ((h.integrable x).div_const _).div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun y => (Real.exp_pos _).le)]
      simp_rw [Real.exp_sub]
      rw [integral_div, integral_div, h.mean]

def ratio (g f : E d → ℝ) : ℝ := Real.exp (-2) * Z f / Z g

theorem ratio_lower
    (hg : Integrable (fun x => Real.exp (g x)) (gaussian d))
    (hf : Integrable (fun x => Real.exp (f x)) (gaussian d))
    (he : ∀ x, g x - f x ≤ 2) : Real.exp (-4) ≤ ratio g f := by
  have h := exp_integral_le hg hf he Set.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [ratio,Z,Z,le_div_iff₀ (integral_exp_pos hg)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos (-4)).le).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  norm_num

/-- The success-weighted proposal, before normalizing its mass. -/
theorem correction
    (hg : Integrable (fun x => Real.exp (g x)) (gaussian d))
    (hf : Integrable (fun x => Real.exp (f x)) (gaussian d)) (φ : E d → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x - g x - 2)) * φ x ∂target g) =
      ENNReal.ofReal (ratio g f) * ∫⁻ x, φ x ∂target f := by
  rw [target,target,lintegral_tilted,lintegral_tilted,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hf' : 0 < Z f := integral_exp_pos hf
  have hg' : 0 < Z g := integral_exp_pos hg
  refine lintegral_congr fun x => ?_
  change ENNReal.ofReal (Real.exp (g x) / Z g) * (ENNReal.ofReal _ * φ x) =
    ENNReal.ofReal (ratio g f) * (ENNReal.ofReal (Real.exp (f x) / Z f) * φ x)
  rw [← mul_assoc,← mul_assoc, ratio, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.exp_sub, Real.exp_sub, Real.exp_neg]
  congr 2
  field_simp

end GaussianTilts.Paper.Fresh
