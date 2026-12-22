module

public import GaussianTilts.ProbeTraceRun

@[expose] public section

/-! Concatenation up to the first successful trial and interpretation of
the resulting sequence by a scalar decision tree. -/

open MeasureTheory ProbabilityTheory
open scoped GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace.Run

open Allocation.Restart

variable {d : ℕ} {f : E d → ℝ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {x : X} {y : Y} {l : Log d} {n : ℕ}

theorem stopped {init : Program (Query d) X (Unit ⊕ Y)}
    {step : ℕ → Program (Query d) (X × Unit) (Unit ⊕ Y)}
    (hu : Run (Program.unroll init step n) f x (.inr y) l) :
    Run (Program.iterateUntil init step) f x y l := by
  constructor
  · intro i hi h hh
    have he := hu.1 i hi h hh
    have hr : (Program.unroll init step n).call x i h ∈ Program.ready (Query d) Unit Y :=
      he.symm ▸ Program.query_ready (l.ask i)
    rw [Program.until_call hr,he]
    rfl
  · intro i hi h hh
    have he := hu.2 i hi h hh
    have hr : (Program.unroll init step n).call x i h ∈ Program.ready (Query d) Unit Y :=
      he.symm ▸ Program.report_ready l.count y
    rw [Program.until_call hr,he]
    rfl

theorem failures {p : ℕ → Program (Query d) X (Unit ⊕ Y)} {logs : ℕ → Log d}
    (hf : ∀ i < n, Run (p i) f x (.inl ()) (logs i)) :
    Run (Program.unroll (Program.retryInit (Query d) X Y) (Program.retryStep p) n)
      f x (.inl ()) (Log.sequence .empty logs n) := by
  induction n with
  | zero => exact Run.pure (g := fun _ : X => (.inl () : Unit ⊕ Y)) (hg := measurable_const)
  | succ n ih =>
    have hs : Run (Program.advance (Program.retryStep p) n) f (x,.inl ()) (.inl ())
        (logs n) := hf n (by omega)
    exact (ih fun i hi => hf i (by omega)).bind hs

theorem retry {p : ℕ → Program (Query d) X (Unit ⊕ Y)} {logs : ℕ → Log d}
    (hf : ∀ i < n, Run (p i) f x (.inl ()) (logs i)) (hs : Run (p n) f x (.inr y) (logs n)) :
    Run (Program.retry p) f x y (Log.sequence .empty logs (n+1)) := by
  have he : Run (Program.advance (Program.retryStep p) n) f (x,.inl ()) (.inr y) (logs n) := hs
  exact stopped (n := n+1) (init := Program.retryInit (Query d) X Y) (step := Program.retryStep p)
    ((failures hf).bind he)

theorem repeatTrials {P : Program (Query d) X (Unit ⊕ Y)} {E : Set X} {out : X → Y}
    {t : ℕ → X} {logs : ℕ → Log d} (ht : t ∈ stops E)
    (hp : ∀ i, Run P f (t i) (Program.answer E out (t i)) (logs i)) :
    Run P.repeatTrials f t (report E out t) (Log.sequence .empty logs (index E t + 1)) := by
  have hi := hit_index ht
  refine retry (logs := logs) (n := index E t) ?_ ?_
  · intro i h
    have he := hp i
    rw [Program.answer,ite_eq_right (hi.1 i h)] at he
    exact he
  · have he := hp (index E t)
    rw [Program.answer,ite_eq_left hi.2] at he
    exact he

theorem follows {P : Program (Query d) ℝ (E d)} {t : ℝ} {z : E d}
    (h : Run P f t z l) : l.Follows (readProgram P) f t z l.count := by
  have hp (i : ℕ) : Program.Agrees (f ∘ point) l.ask i
      (pad i (fun j => f (point (l.ask j.val)))) := by
    intro j hj
    exact dite_eq_left hj
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    exact congrArg (Sum.elim Sum.inl (fun v : ℕ × E d => Sum.inr v.2)) (h.1 i hi _ (hp i))
  · exact congrArg (Sum.elim Sum.inl (fun v : ℕ × E d => Sum.inr v.2)) (h.2 _ le_rfl _ (hp _))

end GaussianTilts.Paper.Balanced.Wrapper.Trace.Run
