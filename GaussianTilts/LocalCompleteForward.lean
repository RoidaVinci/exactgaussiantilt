module

public import GaussianTilts.LocalCompleteStage

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Integrating the terminal dyadic index, the latent tape and the
auxiliary endpoint yields a finite sum of stage laws. -/

open scoped Classical
namespace Full
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

variable {g : Record d β → ℝ≥0∞} {D : Source d β T}

def onInterior (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ) (g : Record d β → ℝ≥0∞)
    (x : Joint d (rows i) β) :=
  if inside x.1 then averageTest l δ i j g x else 0

def forwardStage (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) :=
  forwardRecord ν (angle d i j) (initialPotential l i j) (onInterior l δ i j g)

theorem onInterior_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) :
    Measurable (onInterior l δ i j g) :=
  Measurable.ite (measurable_fst (inside_measurable d))
    (averageTest_measurable hl δ i j hg) measurable_const

theorem stage_integral (ν : Measure β) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) :
    (∫⁻ p, stage ν l δ i j g p ∂innerPairs d) = forwardStage ν l δ i j g := by
  rw [innerPairs, ← lintegral_indicator (inside_measurable d),forwardStage,forwardRecord]
  refine lintegral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : inside p
  · rw [Set.indicator_of_mem (show p ∈ {p | inside p} from hp)]
    refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
    have hm : Measurable (fun w : Fresh d i => averageTest l δ i j g (makeJoint p i j v w)) :=
      (averageTest_measurable hl δ i j hg).comp
        (makeJoint_measurable i j measurable_const measurable_const measurable_id)
    simp only [onInterior, ite_eq_left hp]
    exact lintegral_prod _ hm.aemeasurable
  · rw [Set.indicator_of_notMem (show p ∉ {p | inside p} from hp)]
    simp only [onInterior, ite_eq_right hp,lintegral_zero]

theorem interval_integral (hD : D.Exact ν μ l) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (hg : Measurable g) (p : Pair d) (j : ℕ) :
    (∫⁻ t, g (inner D l δ p (j,t)) ∂μ.prod ((testsLaw d).prod (sheetsLaw d))) =
    ∑ i ∈ Finset.range (lastLevel d+1),
      stage ν l δ i (pathIndex (lastLevel d) j i) g p := by
  let u := initialCenter p (lastLevel d) j
  let V := D.draw u
  have hv := hD u
  have hm : Measurable (fun t : T × Tests d × Sheets d => g (inner D l δ p (j,t))) :=
    hg.comp (inner_measurable D hl δ (p := fun _ => p) (t := fun z => (j,z))
      measurable_const (measurable_const.prodMk measurable_id))
  have hw (i : ℕ) : Measurable (fun v =>
      freshStep l δ i (pathIndex (lastLevel d) j i) g (p,v)) :=
    measurable_fixed_left (freshStep_measurable hl δ i _ hg) p
  rw [lintegral_prod _ hm.aemeasurable]
  change (∫⁻ t, ∫⁻ z, g (select l δ p j (V t) z.1 z.2)
    ∂(testsLaw d).prod (sheetsLaw d) ∂μ) = _
  simp_rw [select_integral hl δ hg]
  rw [lintegral_finsetSum (f := fun i t => freshStep l δ i
    (pathIndex (lastLevel d) j i) g (p,V t)) _ (fun i _ => (hw i).comp hv.measurable)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [stage,latent_path ν l p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  exact hv.lintegral_comp (hw i)

variable [IsProbabilityMeasure μ]

theorem inner_integral (hD : D.Exact ν μ l) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (hg : Measurable g) (p : Pair d) :
    (∫⁻ t, g (inner D l δ p t) ∂interiorLaw d μ) =
    ∑ i ∈ Finset.range (lastLevel d+1), ∫⁻ j, stage ν l δ i j g p ∂intervalLaw d i := by
  have hm : Measurable (fun t => g (inner D l δ p t)) :=
    hg.comp (inner_measurable D hl δ measurable_const measurable_id)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [interval_integral hD hl δ hg p]
  rw [lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact path_lintegral d (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (fun j => stage ν l δ i j g p)

theorem inner_pairs [IsProbabilityMeasure ν] (hD : D.Exact ν μ l)
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (hg : Measurable g) :
    (∫⁻ p, ∫⁻ t, g (inner D l δ p t) ∂interiorLaw d μ ∂innerPairs d) =
      ∑ i ∈ Finset.range (lastLevel d+1), ∫⁻ j, forwardStage ν l δ i j g ∂intervalLaw d i := by
  have hm (i : ℕ) : Measurable (fun z : Pair d × ℕ => stage ν l δ i z.2 g z.1) :=
    measurable_from_prod_countable_left (fun j => stage_measurable hl δ i j hg)
  simp_rw [inner_integral hD hl δ hg]
  rw [lintegral_finsetSum _ (fun i _ => (hm i).lintegral_prod_right')]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lintegral_lintegral_swap (hm i).aemeasurable]
  exact lintegral_congr_ae (Eventually.of_forall fun j => stage_integral ν hl δ i j hg)

theorem forward_integral [IsProbabilityMeasure ν] (hD : D.Exact ν μ l)
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (hg : Measurable g) :
    (∫⁻ x, g (forward D l δ x) ∂(gaussian d).prod (forwardLaw d μ)) =
      (∑ i ∈ Finset.range (lastLevel d+1), ∫⁻ j, forwardStage ν l δ i j g ∂intervalLaw d i) +
        ∫⁻ p, g (.inl p) ∂outerPairs d := by
  rw [← inner_pairs hD hl δ hg]
  have hm : Measurable (fun x => g (forward D l δ x)) := hg.comp (forward_measurable D hl δ)
  exact forward_partition hm (fun p hp t => by simp only [forward,ite_eq_left hp])
    (fun p hp t => by simp only [forward,ite_eq_right hp])

end Full
end GaussianTilts.Local
