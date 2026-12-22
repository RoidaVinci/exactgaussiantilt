module

public import GaussianTilts.MissNoise

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

/-! Refresh a single variable of a product law, retaining all the others. -/
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

def refresh (i : Fin k) (p : (Fin k → X) × X) :=
  Function.update p.1 i p.2

theorem refresh_measurable (i : Fin k) :
    Measurable (refresh (X := X) i) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst j; simpa [refresh] using (measurable_snd (α := Fin k → X) (β := X))
  · simp only [refresh,Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_fst

omit [MeasurableSpace X] in
theorem refresh_preimage (i : Fin k) (s : Fin k → Set X) :
    refresh i ⁻¹' (Set.pi Set.univ s) =
      Set.pi (↑(Finset.univ.erase i) : Set (Fin k)) s ×ˢ s i := by
  ext p
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro j hj
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      simpa [refresh,hij] using h j (mem_univ _)
    · simpa [refresh] using h i (mem_univ _)
  · rintro ⟨h₁,h₂⟩ j _
    by_cases hj : j = i
    · simpa [refresh,hj] using h₂
    · simpa [refresh,hj] using h₁ j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)

theorem refresh_preserving (i : Fin k) (ν : Measure X) [IsProbabilityMeasure ν] :
    MeasurePreserving (refresh i)
      ((Measure.pi (fun _ : Fin k => ν)).prod ν) (Measure.pi (fun _ : Fin k => ν)) := by
  refine ⟨refresh_measurable _,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply (refresh_measurable i) (MeasurableSet.pi countable_univ (fun j _ => hs j)),
    refresh_preimage,Measure.prod_prod, Measure.pi_pi_finset]
  exact Finset.prod_erase_mul _ (fun j => ν (s j)) (Finset.mem_univ i)

end GaussianTilts.Miss.Joint
