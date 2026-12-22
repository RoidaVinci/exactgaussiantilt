module

public import GaussianTilts.LocalCompleteForward

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The private exchange tape is integrated out before the test tape.
This keeps the law of all tests in the exposed record, even after
conditioning on the stopping event. -/

open scoped Classical
namespace Full
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

variable {g : Record d β → ℝ≥0∞} {D : Source d β T}

def tail (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (x : Joint d (rows i) β) (t : TailTape d T) :=
  (D.tailEvent l δ i j x.1 x.2.1).indicator (fun t => g (wrap i j x t.2.2)) t

theorem tail_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g)
    {x : Ω → Joint d (rows i) β} {t : Ω → TailTape d T} (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun w => tail D l δ i j g (x w) (t w)) := by
  simp only [tail,Set.indicator_apply]
  exact Measurable.ite (D.tailEvent_measurable hl δ i j hx.fst hx.snd.fst ht)
    (hg.comp (wrap_measurable i (j := fun _ => j) measurable_const hx ht.snd.snd)) measurable_const

theorem uniform_integral (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) (x : Joint d (rows i) β) (t : T)
    (hp : inside x.1)
    (hb : exchangeAt l i j x.1 x.2.1 (D.draw (initialCenter x.1 i j) t) ∈ Set.Icc (0:ℝ) 1) :
    (∫⁻ z, tail D l δ i j g x (t,z) ∂unitLaw.prod (testsLaw d)) =
      ENNReal.ofReal (exchangeAt l i j x.1 x.2.1 (D.draw (initialCenter x.1 i j) t)) *
        averageTest l δ i j g x := by
  let P := exchangeAt l i j x.1 x.2.1 (D.draw (initialCenter x.1 i j) t)
  have hm : Measurable (fun z : ℝ × Tests d => tail D l δ i j g x (t,z)) :=
    tail_measurable D hl δ i j hg (x := fun _ => x) (t := fun z => (t,z))
      measurable_const (measurable_const.prodMk measurable_id)
  have he (u : ℝ) : (∫⁻ a, tail D l δ i j g x (t,u,a) ∂testsLaw d) =
      (Set.Ioc 0 P).indicator (fun _ => averageTest l δ i j g x) u := by
    by_cases h : u ∈ Set.Ioc 0 P
    · rw [Set.indicator_of_mem h]
      refine lintegral_congr_ae (Eventually.of_forall fun a => ?_)
      simp only [tail,Source.tailEvent,Set.indicator_apply,Set.mem_ofPred_eq,hp,true_and,
        selectedTest]
      simp only [P] at h
      simp only [h,true_and]
    · rw [Set.indicator_of_notMem h]
      simp only [P] at h
      simp only [tail,Source.tailEvent,Set.indicator_apply,Set.mem_ofPred_eq,h,false_and,
        and_false, ↓reduceIte,lintegral_zero]
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [he]
  rw [lintegral_indicator_const measurableSet_Ioc, unitLaw_pass hb,mul_comm]

theorem tail_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (i j : ℕ) (hg : Measurable g) (x : Joint d (rows i) β) :
    (∫⁻ t, tail D l δ i j g x t ∂tailLaw d μ) =
      exchangeMass ν (initialPotential l i j x.1) (l (center x.1 i j)) x.2.1 *
        onInterior l δ i j g x := by
  by_cases hp : inside x.1
  · let u := initialCenter x.1 i j
    have hm : Measurable (fun w => ENNReal.ofReal (exchangeAt l i j x.1 x.2.1 w)) :=
      (exchangeAt_measurable H.measurable i j (p := fun _ => x.1) (v := fun _ => x.2.1)
        measurable_const measurable_const measurable_id).ennreal_ofReal
    have ht : Measurable (tail D l δ i j g x) :=
      tail_measurable D H.measurable δ i j hg (x := fun _ => x) measurable_const measurable_id
    have hb (t : T) :
        exchangeAt l i j x.1 x.2.1 (D.draw u t) ∈ Set.Icc (0:ℝ) 1 :=
      exchange_valid (centers_close H hd hξ hp i j) x.2.1 (D.draw u t)
    have hc : Measurable (fun t => ENNReal.ofReal (exchangeAt l i j x.1 x.2.1 (D.draw u t))) :=
      hm.comp (hD u).measurable
    rw [onInterior,ite_eq_left hp,tailLaw,lintegral_prod _ ht.aemeasurable]
    simp_rw [uniform_integral D H.measurable δ i j hg x _ hp (hb _)]
    rw [lintegral_mul_const _ hc]
    exact congrArg (fun y => y * averageTest l δ i j g x) ((hD u).lintegral_comp hm)
  · simp [tail,Source.tailEvent,hp,onInterior]

end Full
end GaussianTilts.Local
