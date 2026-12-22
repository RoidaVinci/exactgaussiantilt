module

public import GaussianTilts.ProbeTraceEntry

@[expose] public section

/-! For each allocation level the partner is optional. Reading the
remaining records requires passing the filter on the observed scores. -/

open MeasureTheory ProbabilityTheory Classical
open scoped GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {p : Plan} {d : ℕ} (f : E d → ℝ) (hp : p.Valid)

theorem additional_run (j : ℕ) (m : Mark d) (u : Extra p.n d j) :
    ∃ y, Run (Play.attempt hp j (primitives d)) f (m,u) y (additional (rules hp) f m j u) := by
  let a := if j = 0 then m.2.2 else score f m.1 u.1.1
  have h : Run (Play.other p j (primitives d)) f (m,u) a (partner f m j u.1.1) := by
    unfold Play.other partner a
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact Run.pure
    · simp only [ite_eq_right hj]
      exact forward_run f (m.1,u.1.1)
  let w : Play.Stage d (Forward d) p j := ((m,u),a)
  let v : p.Scores j := fun i => score f m.1 (u.1.2 i)
  let l := Log.enumerate (fun i => forward f m.1 (u.1.2 i))
  change ∃ y, Run _ _ _ y (.append (partner f m j u.1.1)
    (if (u.2.1:ℝ) ≤ p.keep j (Play.amount m.2.1) m.2.2 a then l else .empty))
  by_cases he : (u.2.1:ℝ) ≤ p.keep j (Play.amount m.2.1) m.2.2 a
  · rw [ite_eq_left he]
    refine ⟨Play.verdict hp j (w,v),h.bind ?_⟩
    apply Run.branch (show w ∈ Play.live d (Forward d) p j from he)
    apply Run.map (y := v)
    unfold Play.more l
    apply Run.collect
    intro i
    exact forward_run f (m.1,u.1.2 i)
  · rw [ite_eq_right he]
    refine ⟨false,h.bind ?_⟩
    apply Run.other (show w ∉ Play.live d (Forward d) p j from he)
    exact Run.pure

theorem finish_run (u : Board p.n d) (s : Signal d) :
    ∃ y, Run (Try.finish hp (primitives d)) f (u,s) y (finish (rules hp) f u s) := by
  rcases s with _ | z | m
  · exact ⟨.inl (),fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ _ _ => rfl⟩
  · exact ⟨.inr z,fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ _ _ => rfl⟩
  · obtain ⟨y,h⟩ := additional_run f hp u.1 m u.2
    have he : Run (Play.play hp (primitives d)) f (u,m) y (finish (rules hp) f u (.inr (.inr m))) := h
    exact ⟨_,he.map (hg := Try.result_m p d)⟩

theorem trial_run {M : Data d (Forward d) (Wrapper.Reverse d)}
    (h : Implements (primitives d) f M (forwardLaw d) (reverseLaw d)) (t : Trial p.n d) :
    Run (Try.program hp (primitives d)) f t
      (Program.answer (Try.event hp M f) (Try.out hp M f) t) (trial (rules hp) f t) := by
  obtain ⟨y,hy⟩ := finish_run f hp t.2 (start (rules hp) f t.1).2
  have hr : Run (Try.program hp (primitives d)) f t y (trial (rules hp) f t) := by
    apply Run.bind (y := (start (rules hp) f t.1).2)
    · exact begin_run f hp t.1
    · exact hy
  rw [← hr.runs.le.unique (Try.runs hp h t)]
  exact hr

end GaussianTilts.Paper.Balanced.Wrapper.Trace
