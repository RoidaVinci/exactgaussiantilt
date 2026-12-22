module

public import GaussianTilts.LocalInteriorLog

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Formula for the full nonnegative expectation of a function of the
terminal level and score. This is used for reverse sampling, moments and work. -/

variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l : Space d → β → ℝ} {δ : ℝ}
  {f : ℕ → Pair d × ℝ → ℝ≥0∞} {g : Pair d × ℝ → ℝ≥0∞}

def stageWeight (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) (x : Pair d × β) :=
  ENNReal.ofReal (stopMass l δ x.1 i j x.2) *
    freshAverage l δ x.1 i j x.2 (fun s => g (x.1,s))

def stageAverage (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) (p : Pair d) :=
  ∫⁻ v, stageWeight l δ i j g (p,v) ∂latent ν l p i j

theorem stageWeight_measurable (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (i j : ℕ) (hg : Measurable g) : Measurable (stageWeight l δ i j g) :=
  (stopMass_measurable hl δ i j).ennreal_ofReal.mul
    (freshAverage_measurable hl δ i j (f := fun x : (Pair d × β) × ℝ => g (x.1.1,x.2))
      measurable_fst measurable_snd (hg.comp (measurable_fst.fst.prodMk measurable_snd)))

theorem stageAverage_measurable [IsProbabilityMeasure ν] (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (i j : ℕ) (hg : Measurable g) : Measurable (stageAverage ν l δ i j g) :=
  tilted_lin_measurable (initialPotential_measurable hl i j)
    (stageWeight_measurable hl δ i j hg)

theorem levelScore_lintegral (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (p : Pair d) (j : ℕ) (v : β) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ a, ∫⁻ b, f (firstStop l δ p (lastLevel d) j v a)
      (p,selectedScore l δ p j v a b) ∂sheetsLaw d ∂testsLaw d) =
    ∑ i ∈ Finset.range (lastLevel d+1),
      stageWeight l δ i (pathIndex (lastLevel d) j i) (f i) (p,v) := by
  refine (firstStop_lintegral hl δ p j v (fun i =>
    ∫⁻ b, f i (p,sheetScore l δ p i (pathIndex (lastLevel d) j i) v b) ∂sheetsLaw d)).trans ?_
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hm : Measurable (fun s => f i (p,s)) :=
    (hf i).comp (f := fun s => (p,s)) (measurable_const.prodMk measurable_id)
  rw [sheetScore_lintegral hl δ p (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _ _ hm]
  rfl

namespace Source
variable {D : Source d β T}

theorem inner_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (p : Pair d) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (D.interiorLevel l δ p x) (p,D.interiorScore l δ p x)) := by
  refine indexed (f := fun i x => f i (p,D.interiorScore l δ p x))
    (D.interiorLevel_measurable hl δ measurable_const measurable_id) (fun i => ?_)
  exact (hf i).comp (measurable_const.prodMk
    (D.interiorScore_measurable hl δ measurable_const measurable_id))

theorem interval_lintegral [IsProbabilityMeasure μ]
    (hd : D.Exact ν μ l) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (j : ℕ) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, f (D.interiorLevel l δ p (j,x)) (p,D.interiorScore l δ p (j,x))
      ∂μ.prod ((testsLaw d).prod (sheetsLaw d))) =
    ∑ i ∈ Finset.range (lastLevel d+1),
      stageAverage ν l δ i (pathIndex (lastLevel d) j i) (f i) p := by
  let u := initialCenter p (lastLevel d) j
  let V := D.draw u
  have hV := hd u
  let F := fun x : T × Tests d × Sheets d =>
    f (D.interiorLevel l δ p (j,x)) (p,D.interiorScore l δ p (j,x))
  have hF : Measurable F := (D.inner_measurable hl δ p hf).comp
    (f := fun x => (j,x)) (measurable_const.prodMk measurable_id)
  have he (t : T) :
      (∫⁻ a, F (t,a) ∂(testsLaw d).prod (sheetsLaw d)) =
        ∑ i ∈ Finset.range (lastLevel d+1),
          stageWeight l δ i (pathIndex (lastLevel d) j i) (f i) (p,V t) := by
    have hm : Measurable (fun a => F (t,a)) :=
      hF.comp (f := fun a => (t,a)) (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm.aemeasurable]
    exact levelScore_lintegral hl δ p j (V t) hf
  have hw (i : ℕ) : Measurable (fun v =>
      stageWeight l δ i (pathIndex (lastLevel d) j i) (f i) (p,v)) :=
    (stageWeight_measurable hl δ i _ (hf i)).comp (f := fun v => (p,v))
      (measurable_const.prodMk measurable_id)
  change (∫⁻ x, F x ∂μ.prod ((testsLaw d).prod (sheetsLaw d))) = _
  rw [lintegral_prod F hF.aemeasurable]
  simp_rw [he]
  rw [lintegral_finsetSum (f := fun i t => stageWeight l δ i
    (pathIndex (lastLevel d) j i) (f i) (p,V t)) _ (fun i _ => (hw i).comp hV.measurable)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [stageAverage, latent_path ν l p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  exact hV.lintegral_comp (hw i)

theorem interior_lintegral [IsProbabilityMeasure μ]
    (hd : D.Exact ν μ l) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, f (D.interiorLevel l δ p x) (p,D.interiorScore l δ p x) ∂interiorLaw d μ) =
    ∑ i ∈ Finset.range (lastLevel d+1), ∫⁻ j, stageAverage ν l δ i j (f i) p ∂intervalLaw d i := by
  rw [lintegral_prod _ (D.inner_measurable hl δ p hf).aemeasurable]
  simp_rw [interval_lintegral hd hl δ p _ hf]
  rw [lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact path_lintegral d (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (fun j => stageAverage ν l δ i j (f i) p)

end Source
end GaussianTilts.Local
