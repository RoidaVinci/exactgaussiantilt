module

public import GaussianTilts.LocalCompleteRecord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! A test function on the whole record stays inside the test integral.
The indicator of the actual first stop is never replaced by an
unconditional probability. -/

open scoped Classical
namespace Full
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

variable {g : Record d β → ℝ≥0∞} {D : Source d β T}

def selectedTest (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (x : Joint d (rows i) β) (a : Tests d) :=
  (stopEvent l δ x.1 i j x.2.1).indicator (fun t => g (wrap i j x t)) a

def averageTest (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (x : Joint d (rows i) β) :=
  ∫⁻ a, selectedTest l δ i j g x a ∂testsLaw d

def freshStep (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (x : Pair d × β) :=
  ∫⁻ w, averageTest l δ i j g (makeJoint x.1 i j x.2 w) ∂freshLaw d i

def stage (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (p : Pair d) :=
  ∫⁻ v, freshStep l δ i j g (p,v) ∂latent ν l p i j

theorem selectedTest_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) {x : Ω → Joint d (rows i) β}
    {a : Ω → Tests d} (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun z => selectedTest l δ i j g (x z) (a z)) := by
  simp only [selectedTest,Set.indicator_apply]
  exact Measurable.ite (stopEvent_measurable_comp hl δ i j hx.fst hx.snd.fst ha)
    (hg.comp (wrap_measurable i (j := fun _ => j) measurable_const hx ha)) measurable_const

theorem averageTest_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) :
    Measurable (averageTest l δ i j g) :=
  (selectedTest_measurable hl δ i j hg measurable_fst measurable_snd).lintegral_prod_right'

theorem freshStep_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) :
    Measurable (freshStep l δ i j g) := by
  have hm : Measurable (fun z : (Pair d × β) × Fresh d i =>
      averageTest l δ i j g (makeJoint z.1.1 i j z.1.2 z.2)) :=
    (averageTest_measurable hl δ i j hg).comp
      (makeJoint_measurable i j measurable_fst.fst measurable_fst.snd measurable_snd)
  exact hm.lintegral_prod_right'

theorem stage_measurable [IsProbabilityMeasure ν] (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (i j : ℕ) (hg : Measurable g) : Measurable (stage ν l δ i j g) :=
  tilted_lin_measurable (initialPotential_measurable hl i j)
    (freshStep_measurable hl δ i j hg)

theorem freshStep_integral (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (hi : i ≤ lastLevel d) (j : ℕ) (hg : Measurable g) (p : Pair d) (v : β) :
    (∫⁻ a, ∫⁻ b, selectedTest l δ i j g (makeJoint p i j v (sheetAt b i)) a
      ∂sheetsLaw d ∂testsLaw d) = freshStep l δ i j g (p,v) := by
  have hm : Measurable (fun z : Tests d × Sheets d =>
      selectedTest l δ i j g (makeJoint p i j v (sheetAt z.2 i)) z.1) :=
    selectedTest_measurable hl δ i j hg
      (makeJoint_measurable i j measurable_const measurable_const
        ((sheetAt_measurable d i).comp measurable_snd)) measurable_fst
  have hw : Measurable (fun w : Fresh d i =>
      averageTest l δ i j g (makeJoint p i j v w)) :=
    (averageTest_measurable hl δ i j hg).comp
      (makeJoint_measurable i j measurable_const measurable_const measurable_id)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact (sheetAt_law hi).lintegral_comp hw

omit [MeasurableSpace β] in
theorem select_expand (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (j : ℕ) (v : β)
    (g : Record d β → ℝ≥0∞) (a : Tests d) (b : Sheets d) :
    g (select l δ p j v a b) =
      ∑ i ∈ Finset.range (lastLevel d+1),
        selectedTest l δ i (pathIndex (lastLevel d) j i) g
          (makeJoint p i (pathIndex (lastLevel d) j i) v (sheetAt b i)) a :=
  stop_expand l δ p j v a (fun i => g (atLevel p i (pathIndex (lastLevel d) j i) v a b))

theorem select_integral (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (hg : Measurable g) (p : Pair d) (j : ℕ) (v : β) :
    (∫⁻ z, g (select l δ p j v z.1 z.2) ∂(testsLaw d).prod (sheetsLaw d)) =
      ∑ i ∈ Finset.range (lastLevel d+1),
        freshStep l δ i (pathIndex (lastLevel d) j i) g (p,v) := by
  have hm (i : ℕ) : Measurable (fun z : Tests d × Sheets d =>
      selectedTest l δ i (pathIndex (lastLevel d) j i) g
        (makeJoint p i (pathIndex (lastLevel d) j i) v (sheetAt z.2 i)) z.1) :=
    selectedTest_measurable hl δ i _ hg
      (makeJoint_measurable i _ measurable_const measurable_const
        ((sheetAt_measurable d i).comp measurable_snd)) measurable_fst
  simp_rw [select_expand l δ p j v g]
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [lintegral_prod _ (hm i).aemeasurable]
  exact freshStep_integral hl δ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _ hg p v

end Full
end GaussianTilts.Local
