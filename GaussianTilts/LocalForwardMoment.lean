module

public import GaussianTilts.LocalForward

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Integrating over the actual endpoint and forward tape. -/

variable {d : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {l l₀ : Space d → β → ℝ} {δ ξ q : ℝ}

theorem forward_partition {f : Space d × ForwardTape d T → ℝ≥0∞}
    {insidePart : Pair d → InteriorTape d T → ℝ≥0∞} {outsidePart : Pair d → ℝ≥0∞}
    (hf : Measurable f)
    (hi : ∀ p : Pair d, inside p → ∀ t, f (p.1,p.2,t) = insidePart p t)
    (ho : ∀ p : Pair d, ¬ inside p → ∀ t, f (p.1,p.2,t) = outsidePart p) :
    (∫⁻ z, f z ∂(gaussian d).prod (forwardLaw d μ)) =
    (∫⁻ p, ∫⁻ t, insidePart p t ∂interiorLaw d μ ∂innerPairs d) +
    (∫⁻ p, outsidePart p ∂outerPairs d) := by
  have hp := measurePreserving_prodAssoc (gaussian d) (gaussian d) (interiorLaw d μ)
  rw [← hp.lintegral_comp hf]
  let F := fun z : Pair d × InteriorTape d T => f (z.1.1,z.1.2,z.2)
  have hm : Measurable F := hf.comp hp.measurable
  change (∫⁻ z, F z ∂(pairLaw d).prod (interiorLaw d μ)) = _
  rw [lintegral_prod F hm.aemeasurable, ← lintegral_add_compl _ (inside_measurable d)]
  refine congrArg₂ (· + ·) (lintegral_congr_ae ?_) (lintegral_congr_ae ?_)
  · filter_upwards [ae_restrict_mem (μ := pairLaw d) (inside_measurable d)] with p hp
    exact lintegral_congr_ae (Eventually.of_forall fun t => hi p hp t)
  · filter_upwards [ae_restrict_mem (μ := pairLaw d) (inside_measurable d).compl] with p hp
    simp only [F, ho p hp, lintegral_const, measure_univ, mul_one]

namespace Source
variable {D : Source d β T}

theorem forward_formula (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {g : Space d × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (z.1,D.forwardScore l δ z.1 z.2) ∂(gaussian d).prod (forwardLaw d μ)) =
    (∫⁻ p, ∫⁻ t, g (p.1,D.interiorScore l δ p t) ∂interiorLaw d μ ∂innerPairs d) +
      ∫⁻ p, g (p.1,broadScore p) ∂outerPairs d := by
  refine forward_partition (hg.comp (measurable_fst.prodMk (D.forwardScore_measurable hl δ)))
    (fun p hp t => ?_) (fun p hp t => ?_)
  · simp only [forwardScore, ite_eq_left hp]
  · simp only [forwardScore, ite_eq_right hp]

theorem forward_moment (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) :
    (∫⁻ z, ENNReal.ofReal (D.forwardScore l δ z.1 z.2 ^ order)
      ∂(gaussian d).prod (forwardLaw d μ)) ≤ ENNReal.ofReal momentCap := by
  rw [D.forward_formula (g := fun z => ENNReal.ofReal (z.2 ^ order))
    H.measurable δ (by fun_prop), momentCap, add_comm (1:ℝ),
    ENNReal.ofReal_add (by linarith [show 1 ≤ 1+interiorCost from momentCap_ge]) zero_le_one,
    ENNReal.ofReal_one]
  exact add_le_add (interior_moment hd H hξ hD) (broadScore_moment d)

theorem forward_real_moment (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) :
    Integrable (fun z => D.forwardScore l δ z.1 z.2 ^ order) ((gaussian d).prod (forwardLaw d μ)) ∧
    (∫ z, D.forwardScore l δ z.1 z.2 ^ order ∂(gaussian d).prod (forwardLaw d μ)) ≤ momentCap := by
  have hm : Measurable (fun z : Space d × ForwardTape d T => D.forwardScore l δ z.1 z.2 ^ order) :=
    (D.forwardScore_measurable H.measurable δ).pow_const _
  have hn : ∀ᵐ z ∂(gaussian d).prod (forwardLaw d μ), 0 ≤ D.forwardScore l δ z.1 z.2 ^ order :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (D.forwardScore_pos _ _ _ _).le _
  have h := forward_moment hd H hξ hD
  have hi : Integrable (fun z => D.forwardScore l δ z.1 z.2 ^ order)
      ((gaussian d).prod (forwardLaw d μ)) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans momentCap_ge)).mp h⟩

theorem forward_other_moment (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hq : 0 < q) :
    (∫⁻ z, (D.forwardOtherWork l δ z.1 z.2 : ℝ≥0∞)^q
      ∂(gaussian d).prod (forwardLaw d μ)) ≤ ENNReal.ofReal (workMoment q) := by
  have hm : Measurable (fun z : Space d × ForwardTape d T =>
      (D.forwardOtherWork l δ z.1 z.2 : ℝ≥0∞)^q) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)^q)).comp
      (D.forwardOtherWork_measurable H.measurable δ)
  rw [forward_partition (outsidePart := fun _ => 0)
    (insidePart := fun p t => (workCap (D.interiorLevel l δ p t) : ℝ≥0∞)^q)
      hm (fun p hp t => by simp [forwardOtherWork, hp])
      (fun p hp t => by simp [forwardOtherWork, hp, ENNReal.zero_rpow_of_pos hq]),
    lintegral_zero, add_zero]
  exact interior_work_moment hd H hξ hD hq

end Source
end GaussianTilts.Local
