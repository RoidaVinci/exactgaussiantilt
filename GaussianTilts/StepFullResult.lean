module

public import GaussianTilts.StepFullFailure

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

/-! Full law of the tagged result, with the failure atom. The dummy
local record is a successful no-trigger outcome, distinct from failure. -/

variable {ψ : Record d Ω m β → ℝ≥0∞}

variable (p : Sensor d Ω)

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

theorem reference_probability (D : Local.Source d β T) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (m : ℕ) :
    IsProbabilityMeasure (reference p D l δ μ m ρ) :=
  (Measure.isProbabilityMeasure_map_iff (forward_meas p D hl δ).aemeasurable).mpr inferInstance

/-- The reference law in Appendix G.2, retaining the entire seed in every slot.
All randomness for the local record is sampled independently. -/
theorem reference_integral (D : Local.Source d β T) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure T)
    [IsProbabilityMeasure ρ] (hψ : Measurable ψ) :
    (∫⁻ q, ψ q ∂reference p D l δ μ m ρ) =
      ∫⁻ c, if c none ∈ p.request then
        ∫⁻ t, ψ (c,.inr (Local.Full.forward D l δ ((c none).1,t))) ∂Local.forwardLaw d ρ
      else ψ (c,.inl ()) ∂batchLaw d μ m := by
  have hf := forward_meas (m := m) p D hl δ
  have hi : Measurable (fun z => ψ (forward p D l δ z)) := hψ.comp hf
  rw [reference,lintegral_map hψ hf,lintegral_prod _ hi.aemeasurable]
  refine lintegral_congr fun c => ?_
  by_cases hc : c none ∈ p.request
  · simp only [forward,hc,↓reduceIte]
  · simp only [forward,hc,↓reduceIte,lintegral_const,measure_univ,mul_one]

theorem failure_atom (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (n : ℝ) :
    back d μ m ρ n {z | result p D l δ z = .inl ()} =
      ENNReal.ofReal (failure p D l δ n μ m ρ) := by
  have he : {z : Back d Ω m T | result p D l δ z = .inl ()} = (good p D l δ)ᶜ := by
    ext z
    by_cases h : z ∈ good p D l δ <;> simp [result,h]
  rw [he,← failure_probability p hd H hξ hD μ m n, ofReal_measureReal]

/-- An arbitrary nonnegative measurable test may also distinguish the
failure symbol from every successful record. -/
theorem result_integral (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℝ)
    {φ : Unit ⊕ Record d Ω m β → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ z, φ (result p D l δ z) ∂back d μ m ρ n) =
      (∫⁻ q, density p l δ n q * φ (.inr q) ∂reference p D l δ μ m ρ) +
        ENNReal.ofReal (failure p D l δ n μ m ρ) * φ (.inl ()) := by
  have hg := good_meas (m := m) p D H.measurable δ
  rw [← lintegral_add_compl _ hg]
  apply congrArg₂ (· + ·)
  · refine Eq.trans ?_ (joint_integral p hd H hξ hD μ n
      (ψ := fun q => φ (.inr q)) (hφ.comp measurable_inr))
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := back d μ m ρ n) hg] with z hz
    rw [result,ite_eq_left hz]
  · rw [← failure_probability p hd H hξ hD μ m n,ofReal_measureReal,mul_comm]
    refine Eq.trans ?_ (lintegral_const (μ := (back d μ m ρ n).restrict (good p D l δ)ᶜ)
      (φ (.inl ())) |>.trans (by rw [Measure.restrict_apply_univ]))
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := back d μ m ρ n) hg.compl] with z hz
    rw [result,ite_eq_right hz]

/-- The reverse identity in Appendix G.2 as an equality of probability measures on the full
augmented record plus its single failure symbol. -/
theorem result_law (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (n : ℝ) :
    (back d μ m ρ n).map (result p D l δ) =
      ((reference p D l δ μ m ρ).withDensity (density p l δ n)).map Sum.inr +
      ENNReal.ofReal (failure p D l δ n μ m ρ) • Measure.dirac (Sum.inl ()) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hi : Measurable (fun q => φ (.inr q)) := hφ.comp measurable_inr
  rw [lintegral_map hφ (result_meas p D H.measurable δ),lintegral_add_measure,
    lintegral_smul_measure,smul_eq_mul,lintegral_dirac' _ hφ,lintegral_map hφ measurable_inr,
    lintegral_withDensity_eq_lintegral_mul _ (density_meas p H.measurable δ n) hi]
  exact result_integral p hd H hξ hD μ n hφ

end GaussianTilts.Step.Full
