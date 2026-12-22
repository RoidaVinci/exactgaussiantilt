module

public import GaussianTilts.StepFullLocal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

/-! The reverse identity in Appendix G.2, success part. The test can inspect the whole
post-swap array, its pilot seeds, the trigger and all local fields. -/

variable {ψ : Record d Ω m β → ℝ≥0∞}

abbrev back (d : ℕ) (μ : Measure Ω) (m : ℕ) (ρ : Measure T) (n : ℝ) :=
  backLaw d μ m (Local.forwardLaw d ρ) (Local.reverseLaw d ρ) n

variable (p : Sensor d Ω)

def density (l : Space d → β → ℝ) (δ n : ℝ) (z : Record d Ω m β) :=
  ENNReal.ofReal (score p l δ n z / mass d n)

def success (D : Local.Source d β T) (l : Space d → β → ℝ) (δ n : ℝ)
    (μ : Measure Ω) (m : ℕ) (ρ : Measure T) :=
  ((back d μ m ρ n).restrict (good p D l δ)).map (expose p D l δ)

theorem density_meas (hl : Measurable (Function.uncurry l)) (δ n : ℝ) :
    Measurable (density (m := m) p l δ n) :=
  ((score_meas p hl δ n).div_const _).ennreal_ofReal

omit [MeasurableSpace β] in
theorem mixture_point (l : Space d → β → ℝ) (δ n : ℝ)
    (q : Record d Ω m β) (a : ℝ≥0∞) :
    (ENNReal.ofReal (mass d n))⁻¹ *
      (ENNReal.ofReal (p.R q.1) * a +
        ENNReal.ofReal (weight d n) * (ENNReal.ofReal (bonus l δ q / Local.mass d) * a)) =
      density p l δ n q * a := by
  have he : ENNReal.ofReal (weight d n) * ENNReal.ofReal (bonus l δ q / Local.mass d) =
      ENNReal.ofReal (kappa n * bonus l δ q) := by
    rw [← ENNReal.ofReal_mul (weight_pos _ _).le,weight,mul_assoc,
      mul_div_cancel₀ _ (Local.mass_pos d).ne']
  rw [← mul_assoc (ENNReal.ofReal (weight d n)),he, ← add_mul,
    ← ENNReal.ofReal_add (p.R_pos _).le (mul_nonneg (kappa_pos _).le (bonus_nonneg _ _ _)),
    ← mul_assoc,density,ENNReal.ofReal_div_of_pos (mass_pos d n),ENNReal.div_eq_inv_mul]
  rfl

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

theorem central_law (D : Local.Source d β T) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure T)
    [IsProbabilityMeasure ρ] (hψ : Measurable ψ) :
    (∫⁻ z, ψ (central p D l δ z) ∂centralLaw d μ m (Local.forwardLaw d ρ)) =
      ∫⁻ q, ENNReal.ofReal (p.R q.1) * ψ q ∂reference p D l δ μ m ρ := by
  have hf := forward_meas (m := m) p D hl δ
  have hu : Measurable (fun q => ENNReal.ofReal (p.R q.1) * ψ q) :=
    (p.R_meas.comp measurable_fst).ennreal_ofReal.mul hψ
  rw [reference,lintegral_map hu hf]
  exact p.selected_joint μ (ψ := fun z => ψ (forward p D l δ z)) (hψ.comp hf)

theorem split_integral (D : Local.Source d β T) (hl : Measurable (Function.uncurry l))
    (δ n : ℝ) (μ : Measure Ω) (ρ : Measure T) (hψ : Measurable ψ) :
    (∫⁻ z in good p D l δ, ψ (expose p D l δ z) ∂back d μ m ρ n) =
      (ENNReal.ofReal (mass d n))⁻¹ *
        ((∫⁻ z, ψ (central p D l δ z) ∂centralLaw d μ m (Local.forwardLaw d ρ)) +
         ENNReal.ofReal (weight d n) *
          (∫⁻ t in keep p D l δ, ψ (rare D l δ t) ∂localLaw d μ m (Local.reverseLaw d ρ))) := by
  let F := (good p D l δ).indicator (fun z => ψ (expose p D l δ z))
  have hf : Measurable F :=
    (hψ.comp (expose_meas p D hl δ)).indicator (good_meas p D hl δ)
  have hc (z : CentralTape d Ω m (Local.ForwardTape d T)) :
      F (.inl z) = ψ (central p D l δ z) := by
    rw [show F (.inl z) = _ from Set.indicator_of_mem
      (show Sum.inl z ∈ good p D l δ from trivial) (fun z => ψ (expose p D l δ z))]
    rfl
  have hr (z : Rare d Ω m T) : F (.inr z) =
      (keep p D l δ).indicator (fun t => ψ (rare D l δ t)) z := by
    simp only [F,Set.indicator_apply]
    rfl
  rw [← lintegral_indicator (good_meas p D hl δ),back_integral n hf,
    ← lintegral_indicator (keep_meas p D hl δ)]
  simp_rw [hc,hr]

theorem joint_integral (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℝ) (hψ : Measurable ψ) :
    (∫⁻ z in good p D l δ, ψ (expose p D l δ z) ∂back d μ m ρ n) =
      ∫⁻ q, density p l δ n q * ψ q ∂reference p D l δ μ m ρ := by
  have hu : Measurable (fun q => ENNReal.ofReal (p.R q.1) * ψ q) :=
    (p.R_meas.comp measurable_fst).ennreal_ofReal.mul hψ
  rw [split_integral p D H.measurable δ n μ ρ hψ,central_law p D H.measurable δ μ ρ hψ,
    local_law p hd H hξ hD μ hψ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hu, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (mass_pos d n)).ne')]
  exact lintegral_congr fun q => mixture_point p l δ n q (ψ q)

/-- Equality of subprobability measures on the full augmented state. -/
theorem joint_law (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (n : ℝ) :
    success p D l δ n μ m ρ =
      (reference p D l δ μ m ρ).withDensity (density p l δ n) := by
  refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
  rw [success,lintegral_map hψ (expose_meas p D H.measurable δ),
    lintegral_withDensity_eq_lintegral_mul _ (density_meas p H.measurable δ n) hψ]
  exact joint_integral p hd H hξ hD μ n hψ

end GaussianTilts.Step.Full
