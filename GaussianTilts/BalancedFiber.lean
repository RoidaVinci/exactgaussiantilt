module
public import GaussianTilts.BalancedRouteMap
public import GaussianTilts.AllocInsertion

@[expose] public section

/-! Elementary operations on product tapes. A coordinate selected by a prefix may be replaced by a fresh draw. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

namespace Fiber
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]
  {α : Measure A} {β : Measure B} {γ : Measure C} {δ : Measure D}

theorem reverse [SFinite α] [SFinite β] :
    MeasurePreserving Prod.swap (α.prod β) (β.prod α) := Measure.measurePreserving_swap

theorem exchange (α : Measure A) (β : Measure B) (γ : Measure C)
    [SFinite α] [SFinite β] [SFinite γ] :
    MeasurePreserving (fun p : (A × B) × C => ((p.1.1,p.2),p.1.2))
      ((α.prod β).prod γ) ((α.prod γ).prod β) :=
  (measurePreserving_prodAssoc α γ β).symm.comp
    (((MeasurePreserving.id α).prod reverse).comp (measurePreserving_prodAssoc α β γ))

theorem front (α : Measure A) (β : Measure B) (γ : Measure C)
    [SFinite α] [SFinite β] [SFinite γ] :
    MeasurePreserving (fun p : A × B × C => (p.2.1,p.1,p.2.2))
      (α.prod (β.prod γ)) (β.prod (α.prod γ)) :=
  (measurePreserving_prodAssoc β α γ).comp
    ((reverse.prod (MeasurePreserving.id γ)).comp
      (measurePreserving_prodAssoc α β γ).symm)

theorem lift [SFinite β] [SFinite γ] {g : A → B → C}
    (hm : Measurable (Function.uncurry g)) (h : ∀ x, MeasurePreserving (g x) β γ) :
    MeasurePreserving (fun p : A × B => (p.1,g p.1 p.2)) (α.prod β) (α.prod γ) := by
  have hf : Measurable (fun p : A × B => (p.1,g p.1 p.2)) := measurable_fst.prodMk hm
  refine ⟨hf,?_⟩
  ext s hs
  rw [Measure.map_apply hf hs,Measure.prod_apply (hf hs),Measure.prod_apply hs]
  exact lintegral_congr (fun x => ((h x).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet))

theorem eliminate {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {α : Measure A} {β : Measure B} {γ : Measure C}
    {f : A → B} {g : B → C} (hf : MeasurePreserving f α β)
    (hg : Measurable g) (hc : MeasurePreserving (g ∘ f) α γ) :
    MeasurePreserving g β γ := by
  exact ⟨hg,by rw [← hf.map_eq,Measure.map_map hg hf.measurable,hc.map_eq]⟩

theorem insert [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
    {g : (A × B) × C → C} (hg : MeasurePreserving g ((α.prod β).prod γ) γ) :
    MeasurePreserving (fun p : A × (A × B) × C => g ((p.1,p.2.1.2),p.2.2))
      (α.prod ((α.prod β).prod γ)) γ := by
  have he : MeasurePreserving (fun p : A × A × B => (p.1,p.2.2))
      (α.prod (α.prod β)) (α.prod β) := (MeasurePreserving.id α).prod measurePreserving_snd
  exact hg.comp ((he.prod (MeasurePreserving.id γ)).comp
    (measurePreserving_prodAssoc α (α.prod β) γ).symm)

end Fiber

abbrev tape (d : ℕ) := Tape fast d

def refreshDraw (i : ℕ) (p : Draw d (halfCount fast i) × tape d) : tape d :=
  Function.update p.2 i (p.1,(p.2 i).2)

theorem refreshDraw_law (i : ℕ) :
    MeasurePreserving (refreshDraw (d := d) i)
      ((drawLaw d (halfCount fast i)).prod (tapeLaw fast d)) (tapeLaw fast d) := by
  have hr := refresh_law (layerLaw fast d) i
  have hm : Measurable (refreshDraw (d := d) i) :=
    (refresh_measurable (Y := Layer fast d) i).comp
      ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd).snd).prodMk
        measurable_snd)
  refine Fiber.eliminate ((MeasurePreserving.id _).prod hr) hm ?_
  have he := Fiber.insert (α := drawLaw d (halfCount fast i)) (β := nextLaw d) hr
  have hh : refreshDraw (d := d) i ∘ Prod.map id (refresh (Y := Layer fast d) i) =
      fun p => refresh i ((p.1,p.2.1.2),p.2.2) := by
    ext1 p
    simp [refreshDraw,refresh]
  rw [hh]
  exact he

theorem patch_law (i : ℕ) :
    MeasurePreserving (fun p : Route d × Draw d (halfCount fast i) => patch p.1 i p.2)
      ((routeLaw d).prod (drawLaw d (halfCount fast i))) (routeLaw d) := by
  let α := fair (Fin (intervals d))
  have h := ((MeasurePreserving.id α).prod ((refreshDraw_law i).comp Fiber.reverse)).comp
      (measurePreserving_prodAssoc α (tapeLaw fast d) _)
  exact h

theorem patch_forward_law (i : ℕ) :
    MeasurePreserving (fun p : Forward d × Draw d (halfCount fast i) =>
      (p.1.1,patch p.1.2 i p.2))
      ((forwardLaw d).prod (drawLaw d (halfCount fast i))) (forwardLaw d) := by
  exact ((MeasurePreserving.id (fair (Fin 16))).prod (patch_law i)).comp
    (measurePreserving_prodAssoc _ _ _)

end GaussianTilts.Paper.Balanced.Wrapper
