module

public import GaussianTilts.ProgramCompile

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! Standard Borel closure under countable tagged unions, needed for a
random array length. These instances are scoped to Program. -/

namespace Program
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem standardBorel_of_equiv [StandardBorelSpace Y] (e : X ≃ᵐ Y) :
    StandardBorelSpace X := by
  let := upgradeStandardBorel Y
  let : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  have hp : PolishSpace X := e.toEquiv.polishSpace_induced
  have hb : BorelSpace X := by
    constructor
    rw [borel_comap,← BorelSpace.measurable_eq (α := Y)]
    exact e.measurableEmbedding.comap_eq.symm
  infer_instance

theorem standardBorel_of_embedding [StandardBorelSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) : StandardBorelSpace X := by
  have := he.measurableSet_range.standardBorel
  exact standardBorel_of_equiv he.equivRange

scoped instance standardBorel_sigma {ι : Type*} [Countable ι] {D : ι → Type*}
    [∀ i, MeasurableSpace (D i)] [∀ i, StandardBorelSpace (D i)] :
    StandardBorelSpace (Σ i, D i) := by
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat ι
  let e := fun x : Σ i, D i => (c x.1, embeddingReal (D x.1) x.2)
  refine standardBorel_of_embedding (e := e) ⟨?_,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨he,hv⟩ := Prod.mk.inj h
    have hij : i = j := hc he
    subst j
    exact congrArg (Sigma.mk i) ((measurableEmbedding_embeddingReal (D i)).injective hv)
  · intro s hs
    refine MeasurableSpace.measurableSet_iInf.mpr fun i => ?_
    exact (measurable_const (a := c i) |>.prodMk (measurable_embeddingReal (D i))) hs
  · intro s hs
    have he : e '' s =
        ⋃ i, ({c i} : Set ℕ) ×ˢ (embeddingReal (D i) '' (Sigma.mk i ⁻¹' s)) := by
      ext ⟨n,y⟩
      constructor
      · rintro ⟨⟨i,x⟩,hx,h⟩
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
        exact Set.mem_iUnion.mpr ⟨i,h₁.symm,x,hx,h₂⟩
      · intro h
        obtain ⟨i,hi,x,hx,hv⟩ := Set.mem_iUnion.mp h
        exact ⟨⟨i,x⟩,hx,Prod.ext (Eq.symm hi) hv⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => (measurableSet_singleton _).prod
      ((measurableEmbedding_embeddingReal _).measurableSet_image.mpr
        ((sigma_embedding D i).measurable hs))

scoped instance standardBorel_sum [StandardBorelSpace X] [StandardBorelSpace Y] :
    StandardBorelSpace (X ⊕ Y) := by
  let e : X ⊕ Y → Bool × ℝ := Sum.elim (fun x => (false,embeddingReal X x))
    (fun y => (true,embeddingReal Y y))
  refine standardBorel_of_embedding (e := e) ⟨?_,?_,?_⟩
  · rintro (x|y) (u|v) h
    · exact congrArg Sum.inl ((measurableEmbedding_embeddingReal X).injective (Prod.mk.inj h).2)
    · exact False.elim (Bool.false_ne_true (Prod.mk.inj h).1)
    · exact False.elim (Bool.false_ne_true (Prod.mk.inj h).1.symm)
    · exact congrArg Sum.inr ((measurableEmbedding_embeddingReal Y).injective (Prod.mk.inj h).2)
  · exact (measurable_const.prodMk (measurable_embeddingReal X)).sumElim
      (measurable_const.prodMk (measurable_embeddingReal Y))
  · intro s hs
    have he : e '' s =
        ({false} : Set Bool) ×ˢ (embeddingReal X '' (Sum.inl ⁻¹' s)) ∪
        ({true} : Set Bool) ×ˢ (embeddingReal Y '' (Sum.inr ⁻¹' s)) := by
      ext ⟨b,t⟩
      constructor
      · rintro ⟨x|y,h,h'⟩
        · exact Or.inl ⟨(Prod.mk.inj h').1.symm,x,h,(Prod.mk.inj h').2⟩
        · exact Or.inr ⟨(Prod.mk.inj h').1.symm,y,h,(Prod.mk.inj h').2⟩
      · rintro (⟨hb,x,hx,h⟩|⟨hb,y,hy,h⟩)
        · exact ⟨.inl x,hx,Prod.ext (Eq.symm hb) h⟩
        · exact ⟨.inr y,hy,Prod.ext (Eq.symm hb) h⟩
    rw [he]
    exact ((measurableSet_singleton _).prod ((measurableEmbedding_embeddingReal _).measurableSet_image.mpr
      (measurable_inl hs))).union ((measurableSet_singleton _).prod
        ((measurableEmbedding_embeddingReal _).measurableSet_image.mpr (measurable_inr hs)))

end Program

end GaussianTilts
