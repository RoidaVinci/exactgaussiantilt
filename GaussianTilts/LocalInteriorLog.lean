module

public import GaussianTilts.LocalSource

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Log score of the implemented interior forward experiment. -/

variable {d : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure μ]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ} {p : Pair d}

namespace Source
variable {D : Source d β T}

omit [IsProbabilityMeasure μ] in
theorem point_stopLog (hd : D.Exact ν μ l) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (j i : ℕ) :
    (∫ t, stopLog l δ p i (pathIndex (lastLevel d) j i)
      (D.draw (initialCenter p (lastLevel d) j) t) ∂μ) =
    ∫ v, stopLog l δ p i (pathIndex (lastLevel d) j i) v ∂latent ν l p (lastLevel d) j := by
  have hm : Measurable (stopLog l δ p i (pathIndex (lastLevel d) j i)) :=
    (stopLog_measurable hl δ i _).comp (f := fun v => (p,v))
      (measurable_const.prodMk measurable_id)
  have ht := hd (initialCenter p (lastLevel d) j)
  change _ = ∫ v, _ ∂ν.tilted (l (initialCenter p (lastLevel d) j))
  rw [← ht.map_eq, integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable]

theorem fixed_interval_log (hd : D.Exact ν μ l) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (j : ℕ) :
    (∫ x, Real.log (D.interiorScore l δ p (j,x))
      ∂μ.prod ((testsLaw d).prod (sheetsLaw d))) =
      ∑ i ∈ Finset.range (lastLevel d+1),
        ∫ v, stopLog l δ p i (pathIndex (lastLevel d) j i) v
          ∂latent ν l p i (pathIndex (lastLevel d) j i) := by
  let u := initialCenter p (lastLevel d) j
  let V := D.draw u
  have hv : Measurable V := (hd u).measurable
  let f := fun x : T × Tests d × Sheets d =>
    Real.log (selectedScore l δ p j (V x.1) x.2.1 x.2.2)
  have hI : Integrable f (μ.prod ((testsLaw d).prod (sheetsLaw d))) :=
    selectedLog_integrable hl δ measurable_const measurable_const
      (hv.comp measurable_fst) measurable_snd.fst measurable_snd.snd
  have hJ (t : T) : Integrable (fun a : Tests d × Sheets d => f (t,a))
      ((testsLaw d).prod (sheetsLaw d)) :=
    selectedLog_integrable hl δ (v := fun _ => V t) measurable_const measurable_const measurable_const
      measurable_fst measurable_snd
  have hK (i : ℕ) : Integrable (fun t => stopLog l δ p i (pathIndex (lastLevel d) j i) (V t)) μ := by
    have hm : Measurable (stopLog l δ p i (pathIndex (lastLevel d) j i)) :=
      (stopLog_measurable hl δ i _).comp (f := fun v => (p,v))
        (measurable_const.prodMk measurable_id)
    exact ((hd u).integrable_comp hm.aestronglyMeasurable).mpr
      (stopLog_integrable hl _ _ _ _)
  change (∫ x, f x ∂μ.prod ((testsLaw d).prod (sheetsLaw d))) = _
  rw [integral_prod f hI]
  simp_rw [fun t => integral_prod _ (hJ t)]
  simp only [f, selectedLog_integral hl]
  rw [integral_finsetSum _ (fun i _ => hK i)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [latent_path ν l p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  exact point_stopLog hd hl _ _ _ _

theorem interiorLog_eq (hd : D.Exact ν μ l) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) :
    (∫ x, Real.log (D.interiorScore l δ p x) ∂interiorLaw d μ) = interiorLog ν l δ p := by
  rw [integral_prod _ (D.interiorLog_integrable hl _ _)]
  simp_rw [fixed_interval_log hd hl]
  rw [integral_finsetSum _ (fun i _ => interval_integrable _ _ _), interiorLog]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact path_integral d (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (fun j => ∫ v, stopLog l δ p i j v ∂latent ν l p i j)

theorem interiorLog_lower [IsProbabilityMeasure ν] (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hp : inside p) :
    (energy ν (l p.1) - energy ν (l p.2))/δ - logCost ≤
      ∫ x, Real.log (D.interiorScore l δ p x) ∂interiorLaw d μ := by
  rw [interiorLog_eq hD H.measurable]
  exact H.interiorLog_lower hd hξ hp

end Source
end GaussianTilts.Local
