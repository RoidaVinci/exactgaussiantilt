module

public import GaussianTilts.ProgramBind

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

namespace Program
variable {A X Y W Z : Type*} [MeasurableSpace A]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace Z]
  {x : X} {y : Y} {n : ℕ} {f : A → ℝ}

open Classical in
/-- Restrict ordinary control flow to a measurable event. -/
def branch (s : Set X) (hs : MeasurableSet s) (p q : Program A X Y) : Program A X Y where
  step u := if u.1 ∈ s then p.step u else q.step u
  measurable_step := Measurable.ite (hs.preimage measurable_fst) p.measurable_step q.measurable_step

theorem runs_congr {p : Program A X Y} {w : W} {r : Program A W Y}
    (eq : ∀ i h, r.call w i h = p.call x i h) (hp : p.Runs f x y n) :
    r.Runs f w y n := by
  obtain ⟨u,hu,hd⟩ := hp
  exact ⟨u,fun i hi h hh => (eq i h).trans (hu i hi h hh),
    fun i hi h hh => (eq i h).trans (hd i hi h hh)⟩

theorem Runs.branch_true {s : Set X} {p : Program A X Y} (hs : MeasurableSet s)
    (q : Program A X Y) (hx : x ∈ s) (hp : p.Runs f x y n) :
    (branch s hs p q).Runs f x y n :=
  runs_congr (fun _ _ => ite_eq_left hx) hp

theorem Runs.branch_false {s : Set X} {q : Program A X Y} (hs : MeasurableSet s)
    (p : Program A X Y) (hx : x ∉ s) (hq : q.Runs f x y n) :
    (branch s hs p q).Runs f x y n :=
  runs_congr (fun _ _ => ite_eq_right hx) hq

/-- Select a program by a countable measurable index. -/
def select {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (u : X → ι) (hu : Measurable u) (p : ι → Program A X Y) : Program A X Y where
  step z := (p (u z.1)).step z
  measurable_step := by
    have hm : Measurable (fun v : ι × (X × ℕ × Replies) => (p v.1).step v.2) :=
      measurable_from_prod_countable_right fun i => (p i).measurable_step
    exact hm.comp ((hu.comp measurable_fst).prodMk measurable_id)

theorem runs_select {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {u : X → ι} (hu : Measurable u) (p : ι → Program A X Y)
    (h : (p (u x)).Runs f x y n) :
    (select u hu p).Runs f x y n := h

/-- Branch on an explicitly tagged report. -/
def either (p : Program A X Z) (q : Program A Y Z) : Program A (X ⊕ Y) Z where
  step u := Sum.elim (fun x => p.step (x,u.2)) (fun y => q.step (y,u.2)) u.1
  measurable_step := by
    have hm := (p.measurable_step.sumElim q.measurable_step).comp
      (MeasurableEquiv.sumProdDistrib X Y (ℕ × Replies)).measurable
    convert hm using 1
    funext u
    rcases u with ⟨x|y,v⟩ <;> rfl

theorem Runs.inl {p : Program A X Z} {z : Z} (hp : p.Runs f x z n)
    (q : Program A Y Z) :
    (either p q).Runs f (.inl x) z n := hp

theorem Runs.inr {q : Program A Y Z} {z : Z} (hq : q.Runs f y z n)
    (p : Program A X Z) :
    (either p q).Runs f (.inr y) z n := hq

def cases (p : Program A (W × X) Z) (q : Program A (W × Y) Z) :
    Program A (W × (X ⊕ Y)) Z :=
  (either p q).pre _ (MeasurableEquiv.prodSumDistrib W X Y).measurable

theorem Runs.cases_left {w : W} {p : Program A (W × X) Z} {z : Z}
    (hp : p.Runs f (w,x) z n) (q : Program A (W × Y) Z) :
    (cases p q).Runs f (w,.inl x) z n := hp

theorem Runs.cases_right {w : W} {q : Program A (W × Y) Z} {z : Z}
    (hq : q.Runs f (w,y) z n) (p : Program A (W × X) Z) :
    (cases p q).Runs f (w,.inr y) z n := hq

section Sigma
variable {ι : Type*} {D : ι → Type*} [∀ i, MeasurableSpace (D i)]

theorem sigma_embedding (D : ι → Type*) [∀ i, MeasurableSpace (D i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk (β := D) i) := by
  have hinj : Function.Injective (Sigma.mk (β := D) i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  refine ⟨hinj, fun s hs => MeasurableSpace.measurableSet_iInf.mp hs i, ?_⟩
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.mpr fun j => ?_
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
  by_cases h : i = j
  · subst j
    rwa [Set.preimage_image_eq _ hinj]
  · have he : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
      ext x
      exact iff_of_false (fun ⟨_,_,hy⟩ => h (Sigma.mk.inj hy).1) (Set.notMem_empty _)
    rw [he]
    exact MeasurableSet.empty

theorem measurable_sigma_prod [Countable ι] {g : (Σ i, D i) × W → Z}
    (hg : ∀ i, Measurable fun u : D i × W => g (⟨i,u.1⟩,u.2)) :
    Measurable g := by
  intro s hs
  let e := fun i => Prod.map (Sigma.mk (β := D) i) (id (α := W))
  have he : g ⁻¹' s = ⋃ i, e i '' ((g ∘ e i) ⁻¹' s) := by
    ext ⟨⟨i,x⟩,w⟩
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨i,(x,w),h,rfl⟩
    · intro h
      obtain ⟨j,u,hu,hv⟩ := Set.mem_iUnion.mp h
      rw [← hv]
      exact hu
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    ((sigma_embedding D i).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (hg i hs)

/-- Countable branching with a different input type at every level. -/
def sigma [Countable ι] (p : ∀ i, Program A (D i) Y) : Program A (Σ i, D i) Y where
  step u := (p u.1.1).step (u.1.2,u.2)
  measurable_step := measurable_sigma_prod fun i => (p i).measurable_step

theorem runs_sigma [Countable ι] (p : ∀ i, Program A (D i) Y) {i : ι} {d : D i}
    (hp : (p i).Runs f d y n) :
    (sigma p).Runs f ⟨i,d⟩ y n := hp

end Sigma
end Program

end GaussianTilts
