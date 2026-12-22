module

public import GaussianTilts.LatencyGaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

/-! Probability estimates used for the search and correction stages. -/

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {D : Set A} {T : Set (A × B)} {p q : ℝ}

theorem prod_le (hT : MeasurableSet T) (hq : 0 ≤ q)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' T) ≤ q) : (μ.prod ν).real T ≤ q := by
  rw [Measure.real_def, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq, Measure.prod_apply hT]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal q) fun x => ?_).trans ?_
  · exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).mpr (h x)
  · simp

theorem slices (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hp : μ.real D ≤ p) (hq : 0 ≤ q)
    (h : ∀ x ∉ D, ν.real (Prod.mk x ⁻¹' T) ≤ q) :
    (μ.prod ν).real T ≤ p+q := by
  let X : Set (A × B) := Prod.fst ⁻¹' D
  have hm : MeasurableSet X := measurable_fst hD
  have a : (μ.prod ν).real X ≤ p :=
    (measurePreserving_fst.measureReal_preimage hD.nullMeasurableSet).trans_le hp
  have b : (μ.prod ν).real (T ∩ Xᶜ) ≤ q := by
    refine prod_le (hT.inter hm.compl) hq fun x => ?_
    by_cases hx : x ∈ D
    · have he : Prod.mk x ⁻¹' (T ∩ Xᶜ) = ∅ := by ext y; simp [X,hx]
      rw [he, measureReal_empty]
      exact hq
    exact (measureReal_mono (preimage_mono (inter_subset_left : T ∩ Xᶜ ⊆ T))).trans (h x hx)
  have hsub : T ⊆ X ∪ (T ∩ Xᶜ) := by intro x hx; by_cases h' : x ∈ X <;> simp [h', hx]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add a b))

end GaussianTilts.Latency
