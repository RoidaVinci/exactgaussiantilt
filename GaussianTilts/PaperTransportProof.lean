module

public import GaussianTilts.Statements
public import GaussianTilts.TransportExtension
public import GaussianTilts.BridgeExtended

@[expose] public section

/-! Exact statements for Gaussian mixture transport and conditional work. -/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

private theorem observed_input {d : ℕ} {B ξ : ℝ} {f : E d → ℝ} (h : Observed B ξ f) :
    IsObserved B ξ f := by
  obtain ⟨hf,g,hg,he⟩ := h
  refine ⟨hf,g,LipschitzWith.of_dist_le_mul (fun x y => ?_),he⟩
  rw [Real.dist_eq,Real.coe_toNNReal _ (Real.sqrt_nonneg _),dist_eq_norm]
  exact hg x y

/-- A single transport, the Poincaré constant and sharpness in dimension one. -/
theorem theorem7 : TransportClaim := by
  refine ⟨⟨Transport.traceConstant,Transport.traceConstant_positive,?_⟩,?_,?_⟩
  · intro d L ξ f hL _ hξ hf
    have h := observed_input hf
    exact ⟨integral_exp_pos h.integrable_exp,h.probability,Transport.trace_finite hL hξ h⟩
  · intro A hA
    refine ⟨Transport.gapConstant A,Transport.gapConstant_positive _,?_⟩
    intro d L ξ b f hL _ hξ hf hb
    have h := observed_input hf
    have hv := Transport.mixture_finite_poincare hL hξ h hA ((le_abs_self b).trans hb)
    exact ⟨Transport.mixture_probability h.probability b,hv,Transport.best_le hv⟩
  · obtain ⟨c,hc,h⟩ := Transport.linear_best_lower
    refine ⟨c,hc,fun L hL => ?_⟩
    rw [← Transport.linearTilt_eq]
    refine ⟨fun x y => ?_,h L hL⟩
    have he := LipschitzWith.dist_le_mul (Transport.linear_input hL) x y
    rwa [Real.dist_eq,Real.coe_toNNReal _ (by linarith : 0 ≤ L),dist_eq_norm] at he

/-- Conditional work can have infinite moments. The normalization on path
space is the endpoint partition function by the Gaussian pushforward. -/
theorem lemma11 : BridgeClaim := by
  intro d Ω H mΩ mH μ hp w X f hw hX hmap hf hi W r _ hr
  obtain ⟨c,hc,he,h⟩ :=
    BridgeExtended.lemma11_endpoint hw hX hmap hf hi W hr
  refine ⟨c,hc,he,?_⟩
  have hm : Measurable X := hX.mono hw.comap_le le_rfl
  have hz : (∫ t, Real.exp ((f ∘ X) t) ∂μ) = Z f := by
    rw [Z,← hmap,integral_map hm.aemeasurable hf.exp.aestronglyMeasurable]
    rfl
  rw [Measure.tilted,hz] at h
  exact h

end GaussianTilts.Paper
