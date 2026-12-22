module

public import GaussianTilts.StepFullProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

/-! Local branch of the reverse step in Appendix G.2. The failed exchange or failed stopping test
kills the first trial. A fresh pilot for the proposed candidate and all
other slots are drawn from the ordinary product law, and the trigger is
applied just once. No resampling normalization enters this identity. -/

variable {ψ : Record d Ω m β → ℝ≥0∞}

variable (p : Sensor d Ω)

def attempted (ψ : Record d Ω m β → ℝ≥0∞)
    (z : Local.Full.Record d β × Fill d Ω m) :=
  (trigger p).indicator ψ (complete z)

theorem attempted_meas (hψ : Measurable ψ) :
    Measurable (attempted p ψ) :=
  (hψ.indicator (trigger_meas p)).comp complete_meas

theorem local_point (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (ψ : Record d Ω m β → ℝ≥0∞)
    (y : Space d × Local.ForwardTape d T) (a : Fill d Ω m) :
    ENNReal.ofReal (D.forwardScore l δ y.1 y.2 / Local.mass d) *
      attempted p ψ (Local.Full.forward D l δ y,a) =
    ENNReal.ofReal (bonus l δ (forward p D l δ (fill (y,a))) / Local.mass d) *
      ψ (forward p D l δ (fill (y,a))) := by
  let w := Local.Full.forward D l δ y
  have he : complete (w,a) = (Sensor.completed y.1 a,.inr w) := by
    simp only [w,complete,Local.Full.forward_pair]
  have hn : bonus l δ (forward p D l δ (fill (y,a))) =
      p.flag (y.1,a.1)*D.forwardScore l δ y.1 y.2 := forward_bonus p D l δ _
  have hu : complete (w,a) ∈ trigger p ↔ (y.1,a.1) ∈ p.request := by
    rw [he]
    rfl
  rw [hn,attempted]
  by_cases h : (y.1,a.1) ∈ p.request
  · rw [Set.indicator_of_mem (hu.mpr h),he,Sensor.flag,Set.indicator_of_mem h,one_mul]
    simp only [fill,forward,Sensor.completed,attach_first,h,↓reduceIte]
    rfl
  · rw [Set.indicator_of_notMem (mt hu.mp h),Sensor.flag,Set.indicator_of_notMem h,
      zero_mul,zero_div,ENNReal.ofReal_zero,mul_zero,zero_mul]

theorem keep_point (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (ψ : Record d Ω m β → ℝ≥0∞) (z : Local.ReverseTape d T) (a : Fill d Ω m) :
    (keep p D l δ).indicator (fun t => ψ (rare D l δ t)) (z,a) =
      (D.reverseOK l δ).indicator
        (fun t => attempted p ψ (Local.Full.reverse D l δ t,a)) z := by
  by_cases h : z ∈ D.reverseOK l δ
  · simp only [keep,rare,Set.indicator_apply,Set.mem_ofPred_eq,h,true_and,attempted,↓reduceIte]
  · simp only [keep,rare,Set.indicator_apply,Set.mem_ofPred_eq,h,false_and,↓reduceIte]

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

theorem local_insert (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    {f : Local.Full.Record d β → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in D.reverseOK l δ, f (Local.Full.reverse D l δ z) ∂Local.reverseLaw d ρ) =
      ∫⁻ y, ENNReal.ofReal (D.forwardScore l δ y.1 y.2 / Local.mass d) *
        f (Local.Full.forward D l δ y) ∂(gaussian d).prod (Local.forwardLaw d ρ) := by
  have hρ : Measurable (fun y : Space d × Local.ForwardTape d T =>
      ENNReal.ofReal (D.forwardScore l δ y.1 y.2 / Local.mass d)) :=
    ((D.forwardScore_measurable H.measurable δ).div_const _).ennreal_ofReal
  have hu := Local.Full.forward_measurable D H.measurable δ
  have hv := Local.Full.reverse_measurable D H.measurable δ
  rw [← lintegral_map hf hv,Local.Full.joint_law hd H hξ hD,lintegral_map hf hu,
    lintegral_withDensity_eq_lintegral_mul _ hρ
      (show Measurable (fun z => f (Local.Full.forward D l δ z)) from hf.comp hu)]
  rfl

theorem local_seeds (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hψ : Measurable ψ) :
    (∫⁻ z in keep p D l δ, ψ (rare D l δ z) ∂localLaw d μ m (Local.reverseLaw d ρ)) =
      ∫⁻ y, ENNReal.ofReal (D.forwardScore l δ y.1 y.2 / Local.mass d) *
        (∫⁻ a, attempted p ψ (Local.Full.forward D l δ y,a) ∂μ.prod (restLaw d μ m))
          ∂(gaussian d).prod (Local.forwardLaw d ρ) := by
  have hm : Measurable ((keep p D l δ).indicator (fun t => ψ (rare D l δ t))) :=
    (hψ.comp (rare_meas D H.measurable δ)).indicator (keep_meas p D H.measurable δ)
  let F (q : Local.Full.Record d β) :=
    ∫⁻ a, attempted p ψ (q,a) ∂μ.prod (restLaw d μ m)
  have hf : Measurable F := (attempted_meas p hψ).lintegral_prod_right'
  rw [← lintegral_indicator (keep_meas p D H.measurable δ), lintegral_prod _ hm.aemeasurable,
    ← local_insert (f := F) hd H hξ hD hf,
    ← lintegral_indicator (D.reverseOK_measurable H.measurable δ)]
  refine lintegral_congr fun z => ?_
  simp_rw [keep_point]
  by_cases hz : z ∈ D.reverseOK l δ
  · simp only [Set.indicator_of_mem hz,F]
  · simp only [Set.indicator_of_notMem hz,lintegral_zero]

theorem local_law (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hψ : Measurable ψ) :
    (∫⁻ z in keep p D l δ, ψ (rare D l δ z) ∂localLaw d μ m (Local.reverseLaw d ρ)) =
      ∫⁻ q, ENNReal.ofReal (bonus l δ q / Local.mass d) * ψ q ∂reference p D l δ μ m ρ := by
  let F (q : Record d Ω m β) := ENNReal.ofReal (bonus l δ q / Local.mass d) * ψ q
  have hf : Measurable F := ((bonus_meas H.measurable δ).div_const _).ennreal_ofReal.mul hψ
  have hm := forward_meas (m := m) p D H.measurable δ
  have hi := fill_law d μ m (Local.forwardLaw d ρ)
  have hc : Measurable (fun z => F (forward p D l δ z)) := hf.comp hm
  have ha : Measurable (fun z => F (forward p D l δ (fill z))) := hc.comp hi.measurable
  change _ = ∫⁻ q, F q ∂reference p D l δ μ m ρ
  rw [local_seeds p hd H hξ hD μ hψ,reference,lintegral_map hf hm,
    ← hi.lintegral_comp hc,lintegral_prod _ ha.aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun a => local_point p D l δ ψ y a

end GaussianTilts.Step.Full
