module

public import GaussianTilts.MissRamSiteProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM.Sites

/-! Adapting the address of the next unused random word preserves
the stream law. The proof uses finite cylinders, so no assumption of
independence from the earlier choices is needed. -/

open scoped Classical
variable {I J K : Type} [Fintype I] [Fintype J] {n q : ℕ}

theorem extract_law {a : J → I} (ha : Function.Injective a) (q : ℕ) :
    MeasurePreserving (fun T : Field I (Reg q) => T ∘ a)
      (fieldLaw I q) (fieldLaw J q) := by
  let μ := fun _ : I => uniform q
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (a i),?_⟩
  have hi := (iIndepFun_pi (μ := μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).precomp ha
  refine (hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply (a i)).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval μ (a i)).map_eq)

theorem finite_domination [MeasurableSpace J] [MeasurableSingletonClass J]
    {μ ν : Measure J} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ j : J, μ {j} ≤ ν {j}) : μ = ν := by
  refine Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun S _ => ?_)
  have hS : S = ⋃ j ∈ S.toFinset, ({j}:Set J) := by ext;simp
  have hd : Set.PairwiseDisjoint (↑S.toFinset : Set J) (fun j => ({j}:Set J)) :=
    fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne
  rw [hS,measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _),
    measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _)]
  exact Finset.sum_le_sum fun j _ => h j

def inspect (A : Field I K → Field J I) (T : Field I K) := T ∘ A T

theorem inspect_law (A : Field I (Reg q) → Field J I)
    (hi : ∀ T, Function.Injective (A T))
    (hc : ∀ T U, inspect A T = inspect A U → A T = A U) :
    MeasurePreserving (inspect A) (fieldLaw I q) (fieldLaw J q) := by
  have hm := measurable_of_countable (inspect A)
  refine ⟨hm,?_⟩
  have : IsProbabilityMeasure ((fieldLaw I q).map (inspect A)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply finite_domination
  intro z
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  by_cases hz : ∃ T, inspect A T = z
  · obtain ⟨T,rfl⟩ := hz
    rw [← (extract_law (hi T) q).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    refine measure_mono fun U hU => ?_
    change inspect A U = inspect A T at hU
    change U ∘ A T = inspect A T
    rw [← hc U T hU];exact hU
  · have he : inspect A ⁻¹' {z} = ∅ := by ext;simp;exact fun h => hz ⟨_,h⟩
    rw [he,measure_empty]; exact bot_le

def Causal (A : Field I K → Field (Fin n) I) : Prop :=
  ∀ T U i, (∀ j < i, inspect A T j = inspect A U j) → A T i = A U i

theorem causal_law (A : Field I (Reg q) → Field (Fin n) I)
    (hi : ∀ T, Function.Injective (A T)) (hc : Causal A) :
    MeasurePreserving (inspect A) (fieldLaw I q) (fieldLaw (Fin n) q) :=
  inspect_law A hi (fun T U h => funext fun i => hc T U i fun j _ => congrFun h j)

end GaussianTilts.Paper.RAM.Sites
