module

public import GaussianTilts.StepFullLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

/-! The missing mass is a single failure atom. Its probability includes
both rejection inside the local routine and failure of the fresh
trigger. The mean extra score is finite by the unconditioned trial law. -/

variable (p : Sensor d Ω)

theorem failure_branch (D : Local.Source d β T) (hl : Measurable (Function.uncurry l))
    (δ n : ℝ) (μ : Measure Ω) (m : ℕ) (ρ : Measure T) :
    back d μ m ρ n (good p D l δ)ᶜ = (ENNReal.ofReal (mass d n))⁻¹ *
      (ENNReal.ofReal (weight d n) * localLaw d μ m (Local.reverseLaw d ρ) (keep p D l δ)ᶜ) := by
  let f := (good (m := m) p D l δ)ᶜ.indicator (1 : Back d Ω m T → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator (good_meas p D hl δ).compl
  have hc (t : CentralTape d Ω m (Local.ForwardTape d T)) : f (.inl t) = 0 :=
    Set.indicator_of_notMem (show Sum.inl t ∉ (good p D l δ)ᶜ from fun h => h trivial) _
  have hr (t : Rare d Ω m T) : f (.inr t) =
      (keep p D l δ)ᶜ.indicator (1 : Rare d Ω m T → ℝ≥0∞) t := by
    by_cases h : t ∈ keep p D l δ
    · exact (Set.indicator_of_notMem (show Sum.inr t ∉ (good p D l δ)ᶜ from fun he => he h)
        _).trans (Set.indicator_of_notMem (show t ∉ (keep p D l δ)ᶜ from fun he => he h) _).symm
    · exact (Set.indicator_of_mem (show Sum.inr t ∈ (good p D l δ)ᶜ from h)
        _).trans (Set.indicator_of_mem (show t ∈ (keep p D l δ)ᶜ from h)
          (1 : Rare d Ω m T → ℝ≥0∞)).symm
  rw [← lintegral_indicator_one (good_meas p D hl δ).compl,back_integral n hf,
    ← lintegral_indicator_one (keep_meas p D hl δ).compl]
  simp_rw [hc,hr,lintegral_zero,zero_add]

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

theorem rare_mass (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    ENNReal.ofReal (Local.mass d) *
      localLaw d μ m (Local.reverseLaw d ρ) (keep p D l δ) =
    ∫⁻ q, ENNReal.ofReal (bonus l δ q) ∂reference p D l δ μ m ρ := by
  have h := local_law (m := m) p hd H hξ hD μ
    (ψ := fun _ => 1) measurable_const
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ,mul_one] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  rw [← ENNReal.ofReal_mul (Local.mass_pos d).le,mul_div_cancel₀ _ (Local.mass_pos d).ne']

theorem bonus_integrable (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    Integrable (bonus l δ) (reference p D l δ μ m ρ) := by
  refine ⟨(bonus_meas H.measurable δ).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => bonus_nonneg l δ q)).mpr ?_⟩
  rw [← rare_mass p hd H hξ hD μ m]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem rare_mass_real (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    Local.mass d * (localLaw d μ m (Local.reverseLaw d ρ)).real (keep p D l δ) =
      ∫ q, bonus l δ q ∂reference p D l δ μ m ρ := by
  have h := rare_mass p hd H hξ hD μ m
  have hn : 0 ≤ᵐ[reference p D l δ μ m ρ] bonus l δ :=
    Eventually.of_forall fun q => bonus_nonneg l δ q
  rw [← ofReal_integral_eq_lintegral_ofReal (bonus_integrable p hd H hξ hD μ m) hn] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Local.mass_pos d).le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at he
  exact he

def failure (D : Local.Source d β T) (l : Space d → β → ℝ) (δ n : ℝ)
    (μ : Measure Ω) (m : ℕ) (ρ : Measure T) :=
  kappa n / mass d n * (Local.mass d - ∫ q, bonus l δ q ∂reference p D l δ μ m ρ)

/-- Failure probability for the reverse step in Appendix G.2. -/
theorem failure_probability (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (n : ℝ) :
    (back d μ m ρ n).real (good p D l δ)ᶜ = failure p D l δ n μ m ρ := by
  rw [measureReal_def,failure_branch p D H.measurable δ n μ m ρ,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (mass_pos d n).le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos d n).le,
    ← measureReal_def, measureReal_compl (keep_meas p D H.measurable δ),probReal_univ,
    failure, ← rare_mass_real p hd H hξ hD μ m,weight]
  ring

end GaussianTilts.Step.Full
