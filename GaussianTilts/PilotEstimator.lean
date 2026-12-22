module

public import GaussianTilts.PilotAdaptive

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! The complete estimator, including confidence amplification and a proof
of the bound on every fixed real moment of its total query count. -/

variable {d : ℕ} {L ξ τ α r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def badEstimate (f : Space d → ℝ) (τ : ℝ) := {x | τ < |x-logZ f|}

theorem badEstimate_m (f : Space d → ℝ) (τ : ℝ) : MeasurableSet (badEstimate f τ) :=
  measurableSet_lt measurable_const (measurable_id.sub_const _).abs

def refinedAnswer {n : ℕ} (z : ((Unit × ℝ) × ℝ) × (Fin n → Bool)) :=
  reconstruct z.1.1.2 (average z.2)

theorem refinedAnswer_m (n : ℕ) : Measurable (@refinedAnswer n) :=
  reconstruct_meas.comp
    (measurable_fst.fst.snd.prodMk (average_measurable.comp measurable_snd))

def refineProgram (P : Sampler d) (L τ : ℝ) : Randomized d (Unit × ℝ) ℝ :=
  (independent (adapt (experimentProgram P L (refineSteps L τ)) Prod.snd measurable_snd)
    (sampleCount τ)).map refinedAnswer (refinedAnswer_m _)

def refineExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    Execution (refineProgram P L τ) f r
      ((sampleCount τ : ℝ) * experimentCost (unitCost D) (refineSteps L τ)) :=
  (((experimentExecution hL hf hr hD hP (refineSteps_pos L hτ hτ')).pre
    (measurable_snd (α := Unit))).independent hr (sampleCount τ)).map (refinedAnswer_m _)

theorem refine_bound (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    {a : ℝ} (ha : a ∉ miss f (width L (depth L))) :
    seedLaw.real {t | (refineExecution hL hf hr hD hP hτ hτ').value ((),a) t ∈
      badEstimate f τ} ≤ 1/100 := by
  have hab : |logZ f - a| ≤ threshold := by
    have hx : |logZ f-a| ≤ width L (depth L) / 2 := not_lt.mp ha
    linarith [width_final L,threshold_pos]
  let U := experimentExecution hL hf hr hD hP (refineSteps_pos L hτ hτ')
  let s : Set (Fin (sampleCount τ) → Bool) :=
    {y | reconstruct a (average y) ∈ badEstimate f τ}
  have hs : MeasurableSet s := (badEstimate_m _ _).preimage
    (reconstruct_meas.comp (measurable_const.prodMk average_measurable))
  refine ((U.pre (measurable_snd (α := Unit))).independent_law hr _ ((),a) hs).trans_le ?_
  have ht := label_average (U.value_m a) hτ
  have he : seedLaw.real {t | U.value a t = true} =
      labelProbability f L a (refineSteps L τ) := experiment_law hL hf hr hD hP _ a
  rw [he] at ht
  refine (measureReal_mono ?_).trans ht
  intro t h
  exact lt_of_not_ge fun hx => (not_le.mpr h)
    (reconstruct_good hL hξ hf hτ hab hx)

def runProgram (P : Sampler d) (L τ : ℝ) : Randomized d Unit ℝ :=
  link (searchProgram P L (depth L)) (refineProgram P L τ)

def runExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    Execution (runProgram P L τ) f r (oneRunCost (unitCost D) L τ) :=
  (searchExecution hL hf hr hD hP (depth L)).link (refineExecution hL hf hr hD hP hτ hτ') hr

theorem run_bound (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    seedLaw.real {t | (runExecution hL hf hr hD hP hτ hτ').value () t ∈
      badEstimate f τ} ≤ 3/100 := by
  refine ((searchExecution hL hf hr hD hP (depth L)).link_failure
    (refineExecution hL hf hr hD hP hτ hτ') hr () (miss_m _ _) (badEstimate_m _ _)
    (by norm_num : (0:ℝ) ≤ 1/100)
    (fun _ ha => refine_bound hL hξ hf hr hD hP hτ hτ' ha)).trans ?_
  linarith [search_complete hL hξ hf hr hD hP]

def finalProgram (P : Sampler d) (L τ α : ℝ) : Randomized d Unit ℝ :=
  (independent (runProgram P L τ) (boostCount α)).map (fun z => median z.2)
    ((median_measurable _).comp measurable_snd)

def finalExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1) (α : ℝ) :
    Execution (finalProgram P L τ α) f r (fullCost (unitCost D) L τ α) :=
  ((runExecution hL hf hr hD hP hτ hτ').independent hr (boostCount α)).map
    ((median_measurable _).comp measurable_snd)

theorem final_bound (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    seedLaw.real {t | τ < |(finalExecution hL hf hr hD hP hτ hτ' α).value () t - logZ f|} ≤ α := by
  let U := runExecution hL hf hr hD hP hτ hτ'
  refine (U.independent_law hr (boostCount α) ()
    ((badEstimate_m f τ).preimage (median_measurable _))).trans_le ?_
  exact median_confidence (U.value_m ())
    ((run_bound hL hξ hf hr hD hP hτ hτ').trans (by norm_num)) hα hα'

def estimator (P : Sampler d) (L τ α : ℝ) : Estimator d :=
  (finalProgram P L τ α).policy (fun t => ((),t)) (measurable_const.prodMk measurable_id)

theorem estimator_spec (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    (∀ᵐ t ∂seedLaw, (estimator P L τ α).Terminates f t) ∧
    1-α ≤ seedLaw.real {t | |(estimator P L τ α).out f t - logZ f| ≤ τ} ∧
    (estimator P L τ α).cost r f ≤ ENNReal.ofReal (fullCost (unitCost D) L τ α) := by
  let U := finalExecution hL hf hr hD hP hτ hτ' α
  obtain ⟨ht,he,hc⟩ := U.policy ()
  refine ⟨ht,?_,hc⟩
  have hbad : seedLaw.real {t | τ < |U.value () t - logZ f|} ≤ α :=
    final_bound hL hξ hf hr hD hP hτ hτ' hα hα'
  have heq : {t | |(estimator P L τ α).out f t - logZ f| ≤ τ} =ᵐ[seedLaw]
      ({t | τ < |U.value () t - logZ f|}ᶜ : Set ℝ) := by
    filter_upwards [he] with t hx
    change (estimator P L τ α).out f t = U.value () t at hx
    change (|(estimator P L τ α).out f t - logZ f| ≤ τ) ↔ (¬τ < |U.value () t - logZ f|)
    simp [hx]
  rw [measureReal_congr heq,
    measureReal_compl (measurableSet_lt measurable_const ((U.value_m _).sub_const _).abs),
    probReal_univ]
  exact sub_le_sub_left hbad _

end GaussianTilts.Pilot
