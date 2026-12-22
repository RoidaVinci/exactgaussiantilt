module

public import GaussianTilts.MissWordTail

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

section Restrict
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} {A B T : Set X} {δ : ℝ}

/-- On the region where the potentials agree, the larger normalizer gives
the smaller measure. Only the outer tail of that measure is charged. -/
theorem restrict_le (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun x => Real.exp (g x)) μ) (hT : MeasurableSet T)
    (he : ∀ x ∉ T, f x = g x)
    (hz : (∫ x, Real.exp (g x) ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ)
    (ht : (μ.tilted f).real T ≤ δ) (hA : MeasurableSet A)
    (hab : ∀ x ∉ T, x ∈ A → x ∈ B) :
    (μ.tilted f).real A ≤ (μ.tilted g).real B + δ := by
  have := isProbabilityMeasure_tilted hf
  have := isProbabilityMeasure_tilted hg
  have hs : A ⊆ (A ∩ Tᶜ) ∪ T := fun x hx =>
    or_iff_not_imp_right.mpr fun h => ⟨hx,h⟩
  have hb : A ∩ Tᶜ ⊆ B := fun x hx => hab x hx.2 hx.1
  refine le_trans ((measureReal_mono hs).trans (measureReal_union_le _ _)) (add_le_add ?_ ht)
  refine le_trans ?_ (measureReal_mono hb)
  rw [tilted_real_apply hf,tilted_real_apply hg]
  have he' : (∫ x in A ∩ Tᶜ, Real.exp (f x) ∂μ) =
      ∫ x in A ∩ Tᶜ, Real.exp (g x) ∂μ :=
    setIntegral_congr_fun (hA.inter hT.compl) fun x hx => congrArg Real.exp (he x hx.2)
  rw [he']
  exact div_le_div_of_nonneg_left (integral_nonneg fun _ => (Real.exp_pos _).le)
    (integral_exp_pos hg) hz

theorem restrict_abs (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun x => Real.exp (g x)) μ) (hT : MeasurableSet T)
    (he : ∀ x ∉ T, f x = g x)
    (hz : (∫ x, Real.exp (g x) ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ)
    (ht : (μ.tilted f).real T ≤ δ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hab : ∀ x ∉ T, x ∈ A ↔ x ∈ B) :
    |(μ.tilted f).real A - (μ.tilted g).real B| ≤ δ := by
  have := isProbabilityMeasure_tilted hf
  have := isProbabilityMeasure_tilted hg
  have h₁ := restrict_le hf hg hT he hz ht hA (fun x hx => (hab x hx).mp)
  have h₂ := restrict_le hf hg hT he hz ht hA.compl (B := Bᶜ)
    (fun x hx => not_imp_not.mpr (hab x hx).mpr)
  rw [measureReal_compl hA,measureReal_compl hB,probReal_univ,probReal_univ] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem restrict_abs' (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun x => Real.exp (g x)) μ) (hT : MeasurableSet T)
    (he : ∀ x ∉ T, f x = g x)
    (ht : (μ.tilted f).real T ≤ δ) (hu : (μ.tilted g).real T ≤ δ)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hab : ∀ x ∉ T, x ∈ A ↔ x ∈ B) :
    |(μ.tilted f).real A - (μ.tilted g).real B| ≤ δ := by
  rcases le_total (∫ x, Real.exp (g x) ∂μ) (∫ x, Real.exp (f x) ∂μ) with hz|hz
  · exact restrict_abs hf hg hT he hz ht hA hB hab
  · rw [abs_sub_comm]
    exact restrict_abs hg hf hT (fun x h => (he x h).symm) hz hu hB hA
      (fun x h => (hab x h).symm)

end Restrict

variable {d B b : ℕ} {ε : ℝ} {f : E d → ℝ} {R : Fin d → ℝ → ℝ}

theorem finite_tv (he : 0 < ε) (hf : Lip (√(B:ℝ)) f) (hR : ∀ i, Nearest b (R i)) :
    let u := radius d B ε
    roundedTV R (ε/4) f
      (((tilt (f ∘ clip u)).map (output u b R)).map (decodePoint b)) := by
  intro u s hs
  have ho := output_measurable u hR
  have hd : Measurable (decodePoint (M := (u+1)*2^b) (d := d) b) :=
    measurable_of_countable _
  have hm := round_measurable hR
  have h₁ := clip_input u (Real.sqrt_nonneg _) hf
  have h₂ := ((lip_iff (Real.sqrt_nonneg _)).mp hf).integrable_exp
  have h₃ := ((lip_iff (Real.sqrt_nonneg _)).mp h₁).integrable_exp
  rw [Measure.map_map hd ho,measureReal_def,measureReal_def,Measure.map_apply (hd.comp ho) hs,
    Measure.map_apply hm hs]
  refine restrict_abs' h₃ h₂ (outside_measurable d u) ?_
    (tilted_tail h₁ he) (tilted_tail hf he) ((hd.comp ho) hs) (hm hs) ?_
  · intro x hx
    exact congrArg f (clip_eq (le_of_not_gt hx))
  · intro x hx
    simp only [mem_preimage, Function.comp_apply,output_decode hR (le_of_not_gt hx)]

end GaussianTilts.Miss.Word
