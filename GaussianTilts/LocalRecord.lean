module

public import GaussianTilts.LocalInteriorLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Aggregation over the actual stopping rule. Every identity is tested
against an arbitrary measurable function of the exposed pair and score. -/

open scoped Classical
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {f : ℕ → Pair d × ℝ → ℝ≥0∞} {g : Pair d × ℝ → ℝ≥0∞}

abbrev innerPairs (d : ℕ) := (pairLaw d).restrict {p | inside p}
abbrev outerPairs (d : ℕ) := (pairLaw d).restrict {p | inside p}ᶜ

def jointScore (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ) (x : Joint d (rows i) β) :=
  score (coeff i) (signal l δ (halfWidth d i) (bias i) (center x.1 i j) x.2.1 x.2.2.2)
    x.2.2.1

def stopped (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) (x : Joint d (rows i) β) :=
  if inside x.1 then ENNReal.ofReal (stopMass l δ x.1 i j x.2.1) *
    g (x.1,jointScore l δ i j x) else 0

def levelForward (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) :=
  forwardRecord ν (angle d i j) (initialPotential l i j) (stopped l δ i j g)

def levelReverse (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) :=
  reverseRecord ν (angle d i j) (coeff i) (initialPotential l i j) (currentPotential l i)
    (trialSignal l δ (halfWidth d i) (bias i)) (stopped l δ i j g)

def timesScore (g : Pair d × ℝ → ℝ≥0∞) (x : Pair d × ℝ) := ENNReal.ofReal x.2 * g x

theorem jointScore_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ) :
    Measurable (jointScore l δ i j) :=
  score_measurable_comp (coeff i) (signal_measurable hl δ (halfWidth d i) (bias i)
    ((center_cont i j).measurable.comp measurable_fst) measurable_snd.fst measurable_snd.snd.snd)
    measurable_snd.snd.fst

theorem stopped_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) : Measurable (stopped l δ i j g) := by
  have hs : Measurable (fun x : Joint d (rows i) β => stopMass l δ x.1 i j x.2.1) :=
    (stopMass_measurable hl δ i j).comp
    (f := fun x : Joint d (rows i) β => (x.1,x.2.1))
    (measurable_fst.prodMk measurable_snd.fst)
  exact Measurable.ite (measurable_fst (inside_measurable d))
    (hs.ennreal_ofReal.mul (hg.comp (measurable_fst.prodMk (jointScore_measurable hl δ i j))))
    measurable_const

theorem timesScore_measurable (hg : Measurable g) : Measurable (timesScore g) :=
  measurable_snd.ennreal_ofReal.mul hg

omit [IsProbabilityMeasure ν] in
theorem levelForward_formula (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) :
    (∫⁻ p, stageAverage ν l δ i j g p ∂innerPairs d) = levelForward ν l δ i j g := by
  rw [innerPairs, ← lintegral_indicator (inside_measurable d), levelForward, forwardRecord]
  refine lintegral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : inside p
  · rw [Set.indicator_of_mem (show p ∈ {p | inside p} from hp)]
    simp only [stageAverage, stageWeight, freshAverage, stopped, ite_eq_left hp,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  · rw [Set.indicator_of_notMem (show p ∉ {p | inside p} from hp)]
    simp only [stopped, ite_eq_right hp, lintegral_zero]

theorem level_reverse_formula (H : Regular ν l l₀ δ ξ) (i j : ℕ) (hg : Measurable g) :
    levelReverse ν l δ i j g = levelForward ν l δ i j (timesScore g) := by
  rw [levelReverse, levelForward, reverse_joint (P := initialPotential l i j) (Q := currentPotential l i)
    (rows_pos i) (angle d i j) (coeff_pos i).le
    (fun _ => H.finite _) (fun _ => H.finite _)
    (initialPotential_measurable H.measurable i j)
    (trialSignal_measurable H.measurable δ (halfWidth d i) (bias i))
    (stopped_measurable H.measurable δ i j hg)]
  congr 1
  ext1 x
  change ENNReal.ofReal (jointScore l δ i j x) * stopped l δ i j g x = _
  rw [stopped, stopped]
  split
  · rw [timesScore, mul_left_comm]
  · exact mul_zero _

namespace Source
variable {D : Source d β T}

theorem inner_pairs_formula (hD : D.Exact ν μ l) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ p, ∫⁻ x, f (D.interiorLevel l δ p x) (p,D.interiorScore l δ p x)
      ∂interiorLaw d μ ∂innerPairs d) =
    ∑ i ∈ Finset.range (lastLevel d+1), ∫⁻ j, levelForward ν l δ i j (f i) ∂intervalLaw d i := by
  have hM (i : ℕ) : Measurable (fun x : Pair d × ℕ =>
      stageAverage ν l δ i x.2 (f i) x.1) :=
    measurable_from_prod_countable_left (fun j => stageAverage_measurable hl δ i j (hf i))
  simp_rw [interior_lintegral hD hl δ _ hf]
  rw [lintegral_finsetSum _ (fun i _ => (hM i).lintegral_prod_right')]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lintegral_lintegral_swap (hM i).aemeasurable]
  exact lintegral_congr_ae (Eventually.of_forall fun j => levelForward_formula ν l δ i j (f i))

theorem inner_pairs_reverse (hD : D.Exact ν μ l) (H : Regular ν l l₀ δ ξ) (hg : Measurable g) :
    (∑ i ∈ Finset.range (lastLevel d+1), ∫⁻ j, levelReverse ν l δ i j g ∂intervalLaw d i) =
    ∫⁻ p, ∫⁻ x, ENNReal.ofReal (D.interiorScore l δ p x) * g (p,D.interiorScore l δ p x)
      ∂interiorLaw d μ ∂innerPairs d := by
  simp_rw [level_reverse_formula H _ _ hg]
  exact (inner_pairs_formula (f := fun _ => timesScore g) hD H.measurable δ
    (fun _ => timesScore_measurable hg)).symm

end Source
end GaussianTilts.Local
