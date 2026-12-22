module

public import GaussianTilts.ProbeTraceSpec
public import GaussianTilts.ProbeWitness

@[expose] public section

/-! Composition of exact ordered transcripts for adaptive scalar programs. -/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

variable {d : ℕ} {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def Run (p : Program (Query d) X Y) (f : E d → ℝ) (x : X) (y : Y) (l : Log d) : Prop :=
  (∀ i < l.count, ∀ h, Program.Agrees (f ∘ point) l.ask i h → p.call x i h = .inl (l.ask i)) ∧
  (∀ i ≥ l.count, ∀ h, Program.Agrees (f ∘ point) l.ask l.count h → p.call x i h = .inr (l.count,y))

namespace Run
variable {p : Program (Query d) X Y} {q : Program (Query d) (X × Y) Z}
  {f : E d → ℝ} {x : X} {y : Y} {z : Z} {l u : Log d}

theorem runs (h : Run p f x y l) : p.Runs (f ∘ point) x y l.count := ⟨l.ask,h⟩

theorem pure {g : X → Y} {hg : Measurable g} :
    Run (Program.pure _ g hg) f x (g x) .empty :=
  ⟨fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ _ _ => rfl⟩

theorem query {a : X → Query d} {ha : Measurable a} :
    Run (Program.query a ha) f x (f (point (a x))) (.single (a x)) := by
  constructor
  · intro i hi h _
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    rfl
  · intro i hi h hh
    change 1 ≤ i at hi
    simp only [Program.query,Program.call,ite_eq_right (show i ≠ 0 by omega),hh 0 (by exact Nat.zero_lt_one)]
    rfl

theorem bind (hp : Run p f x y l) (hq : Run q f (x,y) z u) :
    Run (p.bind q) f x z (.append l u) := by
  unfold Run Log.append
  change (∀ i < l.count + u.count, ∀ h,
    Program.Agrees (f ∘ point) (Program.concat l.count l.ask u.ask) i h → _) ∧
    (∀ i ≥ l.count + u.count, ∀ h,
    Program.Agrees (f ∘ point) (Program.concat l.count l.ask u.ask) (l.count + u.count) h → _)
  constructor
  · intro i hi h hh
    rw [Program.call_bind]
    by_cases ht : i < l.count
    · rw [hp.1 i ht h (hh.left le_rfl ht.le)]
      simp only [Sum.elim_inl,ite_eq_left ht]
    · rw [hp.2 i (by omega) h (hh.left (by omega) le_rfl),Sum.elim_inr,
        hq.1 (i-l.count) (by omega) _ (hh.right (by omega))]
      simp only [Program.addCost,Sum.map_inl,id_eq,ite_eq_right ht]
  · intro i hi h hh
    rw [Program.call_bind,hp.2 i (by omega) h (hh.left (by omega) le_rfl),Sum.elim_inr,
      hq.2 (i-l.count) (by omega) _ (hh.right le_rfl)]
    rfl

theorem post {g : Y → Z} {hg : Measurable g} (hp : Run p f x y l) :
    Run (p.post g hg) f x (g y) l := by
  exact ⟨fun i hi h hh => First.post_query (hp.1 i hi h hh),fun i hi h hh =>
    congrArg (Sum.map id (fun t : ℕ × Y => (t.1,g t.2))) (hp.2 i hi h hh)⟩

theorem map {g : X × Y → Z} {hg : Measurable g} (hp : Run p f x y l) :
    Run (p.map g hg) f x (g (x,y)) l := by
  refine ⟨fun i hi h hh => First.bind_query (hp.1 i hi h hh),?_⟩
  intro i hi h hh
  rw [Program.map,Program.call_bind,hp.2 i hi h hh]
  rfl

theorem pair {v : Program (Query d) X Z} (hp : Run p f x y l) (hv : Run v f x z u) :
    Run (p.pair v) f x (y,z) (.append l u) := by
  unfold Program.pair
  apply hp.bind
  exact Run.map (p := v.pre Prod.fst (measurable_fst (β := Y))) (x := (x,y)) (y := z)
    (g := fun t => (t.1.2,t.2)) hv

theorem loop {step : ℕ → Program (Query d) (X × Y) Y} {v : ℕ → Y} {logs : ℕ → Log d}
    (n : ℕ) (h₀ : Run p f x (v 0) l)
    (hs : ∀ i < n, Run (step i) f (x,v i) (v (i+1)) (logs i)) :
    Run (Program.loop p step n) f x (v n) (Log.sequence l logs n) := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact (ih (fun k hk => hs k (by omega))).bind (hs n (by omega))

theorem collectFin {n : ℕ} {P : Fin n → Program (Query d) X Y} {v : Fin n → Y}
    {logs : Fin n → Log d} (hs : ∀ j, Run (P j) f x (v j) (logs j)) :
    Run (Program.collectFin n P) f x v (Log.array n logs) := by
  induction n with
  | zero =>
    rw [show v = fun j => Fin.elim0 j from funext fun j => Fin.elim0 j,Program.collectFin]
    exact pure
  | succ n ih =>
    have ht := ih (P := fun j => P j.succ) (v := fun j => v j.succ)
      (logs := fun j => logs j.succ) (fun j => hs j.succ)
    have he : (Fin.cons (v 0) (fun j : Fin n => v j.succ) : Fin (n+1) → Y) = v := by
      funext j
      cases j using Fin.cases <;> simp
    rw [Program.collectFin,Log.array]
    convert ((hs 0).pair ht).post (hg := Program.measurable_fin_cons n) using 1
    exact he.symm

theorem collect {ι : Type} [Fintype ι] {P : ι → Program (Query d) X Y} {v : ι → Y}
    {logs : ι → Log d} (hs : ∀ j, Run (P j) f x (v j) (logs j)) :
    Run (Program.collect P) f x v (Log.enumerate logs) := by
  let e := Fintype.equivFin ι
  have ht := collectFin (P := fun j => P (e.symm j)) (v := fun j => v (e.symm j))
    (logs := fun j => logs (e.symm j)) (fun j => hs (e.symm j))
  have hm : Measurable (fun t : Fin (Fintype.card ι) → Y => fun j => t (e j)) :=
    Measurable.of_eval fun j => measurable_pi_apply (e j)
  have hr := ht.post (hg := hm)
  simp only [Equiv.symm_apply_apply] at hr
  exact hr

theorem branch {s : Set X} {hs : MeasurableSet s} {v : Program (Query d) X Y}
    (h : x ∈ s) (hp : Run p f x y l) : Run (Program.branch s hs p v) f x y l := by
  simpa only [Run,Program.branch,Program.call,ite_eq_left h] using hp

theorem other {s : Set X} {hs : MeasurableSet s} {v : Program (Query d) X Y}
    (h : x ∉ s) (hp : Run p f x y l) : Run (Program.branch s hs v p) f x y l := by
  simpa only [Run,Program.branch,Program.call,ite_eq_right h] using hp

end Run
end GaussianTilts.Paper.Balanced.Wrapper.Trace
