module

public import GaussianTilts.PaperReverseProofBranches

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
namespace Reverse

variable {d m : ℕ} {U Ω : Type} [MeasurableSpace U] [MeasurableSpace Ω]

variable {p : Slot d → ℝ × ℝ} {F : E d × U → Ω} {s : E d × Ω → ℝ}
  {μ : Measure U} {Q : Measure (Unit ⊕ (E d × Ω))} {K : ℝ}

section
variable {X : Type} [MeasurableSpace X]

def ok (X : Type) : Set (Unit ⊕ X) := Set.range Sum.inr
theorem ok_m (X : Type) [MeasurableSpace X] : MeasurableSet (ok X) := measurableSet_range_inr

theorem success_mass (P : Measure (Unit ⊕ X)) :
    (∫⁻ z, successTest (fun _ => 1) z ∂P) = P (ok X) := by
  rw [← lintegral_indicator_one (ok_m X)]
  exact lintegral_congr fun z => by cases z <;> simp [successTest,ok]

theorem separate (P : Measure (Unit ⊕ X)) {ψ : Unit ⊕ X → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, ψ z ∂P) =
      (∫⁻ z, successTest (fun x => ψ (.inr x)) z ∂P) + P (ok X)ᶜ * ψ (.inl ()) := by
  let H := successTest (fun x : X => ψ (.inr x))
  let G := (ok X)ᶜ.indicator (fun _ : Unit ⊕ X => ψ (.inl ()))
  have hh : Measurable H := successTest_m (hψ.comp measurable_inr)
  have he : (∫⁻ z, ψ z ∂P) = ∫⁻ z, H z + G z ∂P := by
    refine lintegral_congr fun z => ?_
    rcases z with _|x <;> simp [H,G,successTest,ok]
  rw [he,lintegral_add_left hh]
  apply congrArg₂ (· + ·) rfl
  rw [show (∫⁻ z, G z ∂P) = _ from lintegral_indicator (ok_m X).compl _
    (μ := P),lintegral_const,Measure.restrict_apply_univ,mul_comm]

end

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]

instance reference_probability : IsProbabilityMeasure (reference p μ F m) := by
  unfold reference
  infer_instance

instance rare_probability : IsProbabilityMeasure (rare p Q m) := by
  unfold rare
  infer_instance

omit [IsProbabilityMeasure Q] in
theorem rare_mass (hp : Measurable p) (hF : Measurable F) (hs : Measurable s) (hK : 0 < K)
    (hQ : LocalLaw μ F s K Q) (m : ℕ) :
    ENNReal.ofReal K * rare p Q m (ok _) =
      ∫⁻ z, ENNReal.ofReal (extra s z) ∂reference p μ F m := by
  have h := rare_law (m := m) hp hF hs hQ (φ := fun _ => 1) measurable_const
  simp only [success_mass,mul_one] at h
  rw [h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul hK.le,mul_div_cancel₀ _ hK.ne']

theorem finite_extra (hp : Measurable p) (hF : Measurable F) (hs : Measurable s)
    (h₀ : ∀ z, 0 ≤ s z) (hK : 0 < K) (hQ : LocalLaw μ F s K Q) (m : ℕ) :
    Integrable (extra s) (reference p μ F m) := by
  refine ⟨(extra_m hs).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (extra_nonneg h₀))).mpr ?_⟩
  rw [← rare_mass hp hF hs hK hQ m]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem missing (hp : Measurable p) (hF : Measurable F) (hs : Measurable s)
    (h₀ : ∀ z, 0 ≤ s z) (hK : 0 < K) (hQ : LocalLaw μ F s K Q) (m : ℕ) :
    K * (rare p Q m).real (ok _)ᶜ = K - ∫ z, extra s z ∂reference p μ F m := by
  have h := rare_mass hp hF hs hK hQ m
  have hn : 0 ≤ᵐ[reference p μ F m] extra s := Filter.Eventually.of_forall (extra_nonneg h₀)
  rw [← ofReal_integral_eq_lintegral_ofReal (finite_extra hp hF hs h₀ hK hQ m) hn] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),← measureReal_def] at he
  rw [measureReal_compl (ok_m _),probReal_univ,← he,mul_sub,mul_one]

end Reverse
end GaussianTilts.Paper
