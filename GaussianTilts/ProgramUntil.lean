module

public import GaussianTilts.ProgramBorel
public import GaussianTilts.AllocRestartCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! Measurable unbounded control flow. There is no lower bound on the number
of queries per iteration. The simulator chooses the first finite unrolling
that requests another reply or reaches a final value. All longer unrollings
then give exactly that same decision. -/

namespace Program
open Allocation

variable {A X S Y : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace S] [MeasurableSpace Y]

def ready (A S Y : Type*) : Set (Action A (S ⊕ Y)) :=
  Set.range Sum.inl ∪ (Sum.inr '' (Set.univ ×ˢ Set.range Sum.inr))

theorem ready_measurable : MeasurableSet (ready A S Y) :=
  measurableSet_range_inl.union (MeasurableSet.univ.prod measurableSet_range_inr).inr_image

omit [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Y] in
theorem query_ready (a : A) : Sum.inl a ∈ ready A S Y :=
  Or.inl ⟨a,rfl⟩

omit [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Y] in
theorem report_ready (n : ℕ) (y : Y) : Sum.inr (n,.inr y) ∈ ready A S Y :=
  Or.inr ⟨(n,.inr y),⟨Set.mem_univ _,y,rfl⟩,rfl⟩

variable [Nonempty A]

def finish : Action A (S ⊕ Y) → Action A Y :=
  Sum.elim Sum.inl (fun v =>
    Sum.elim (fun _ : S => .inl (Classical.choice ‹Nonempty A›))
      (fun y : Y => .inr (v.1,y)) v.2)

theorem finish_measurable : Measurable (finish (A := A) (S := S) (Y := Y)) := by
  apply Measurable.sumElim measurable_inl
  exact measurable_cases (W := ℕ × (S ⊕ Y)) (Z := Action A Y) (e := Prod.snd)
    (l := fun _ => .inl (Classical.choice ‹Nonempty A›))
    (r := fun t => .inr (t.1.1,t.2)) measurable_snd measurable_const
    (measurable_inr.comp (measurable_fst.fst.prodMk measurable_snd))

variable (init : Program A X (S ⊕ Y)) (step : ℕ → Program A (X × S) (S ⊕ Y))

def advance (step : ℕ → Program A (X × S) (S ⊕ Y)) (i : ℕ) :=
  cases (step i) (pure A (fun t : X × Y => Sum.inr t.2) (measurable_inr.comp measurable_snd))

def unroll (k : ℕ) := loop init (advance step) k

variable {init step} {x : X} {i n : ℕ} {h : Replies}

omit [Nonempty A] in
theorem unroll_next (hr : (unroll init step n).call x i h ∈ ready A S Y) :
    (unroll init step (n+1)).call x i h = (unroll init step n).call x i h := by
  change ((unroll init step n).bind (advance step n)).call x i h = _
  rw [call_bind]
  rcases hr with ⟨a,ha⟩|⟨⟨c,v⟩,⟨_,y,hy⟩,hv⟩
  · rw [← ha]
    rfl
  · change Sum.inr y = v at hy
    subst v
    rw [← hv]
    rfl

omit [Nonempty A] in
theorem unroll_stable (hr : (unroll init step n).call x i h ∈ ready A S Y)
    {m : ℕ} (hm : n ≤ m) :
    (unroll init step m).call x i h = (unroll init step n).call x i h := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    have hr' : (unroll init step m).call x i h ∈ ready A S Y := ih.symm ▸ hr
    exact (unroll_next hr').trans ih

variable (init step)

def stages (v : X × ℕ × Replies) (n : ℕ) := (unroll init step n).step v

omit [Nonempty A] in
theorem stages_measurable : Measurable (stages init step) :=
  Measurable.of_eval fun n => (unroll init step n).measurable_step

/-- A state in the left summand means continue, a value in the right
summand means return. The null case of an infinite internal loop may use a
dummy query. Every finite successful run is certified below. -/
def iterateUntil : Program A X Y where
  step v := finish (Allocation.Restart.report (ready A S Y) id (stages init step v))
  measurable_step := finish_measurable.comp
    ((Restart.report_measurable ready_measurable measurable_id).comp
      (stages_measurable init step))

variable {init step}

theorem until_call (hr : (unroll init step n).call x i h ∈ ready A S Y) :
    (iterateUntil init step).call x i h = finish ((unroll init step n).call x i h) := by
  let t := stages init step (x,i,h)
  have hh := Restart.hit_index (E := ready A S Y)
    (show t ∈ Restart.stops (ready A S Y) from ⟨n,hr⟩)
  have hle : Restart.index (ready A S Y) t ≤ n :=
    le_of_not_gt fun hlt => hh.1 n hlt hr
  exact congrArg finish (unroll_stable (init := init) (step := step) (x := x)
    (i := i) (h := h) hh.2 hle).symm

variable {f : A → ℝ} {y : Y} {c : ℕ}

theorem runs_until (hu : (unroll init step n).Runs f x (.inr y) c) :
    (iterateUntil init step).Runs f x y c := by
  obtain ⟨q,hq,hd⟩ := hu
  refine ⟨q,?_,?_⟩
  · intro i hi u hh
    have he := hq i hi u hh
    have hr : (unroll init step n).call x i u ∈ ready A S Y := he.symm ▸ query_ready (q i)
    rw [until_call hr,he]
    rfl
  · intro i hi u hh
    have he := hd i hi u hh
    have hr : (unroll init step n).call x i u ∈ ready A S Y := he.symm ▸ report_ready c y
    rw [until_call hr,he]
    rfl

theorem runsLE_until (hu : (unroll init step n).RunsLE f x (.inr y) c) :
    (iterateUntil init step).RunsLE f x y c := by
  obtain ⟨k,hk,hu⟩ := hu
  exact ⟨k,hk,runs_until hu⟩

end Program

end GaussianTilts
