module

public import GaussianTilts.ProbeTraceReverse

@[expose] public section

/-! The ordinary pool and the reverse experiment as inputs to one trial. -/

open MeasureTheory ProbabilityTheory Classical
open scoped GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {p : Plan} {d : ℕ} (f : E d → ℝ) (hp : p.Valid)

theorem pool_run (v : Leave.Deck d) :
    Run (Leave.calls d) f v (Leave.values f v.1) (poolLog v.1) := by
  unfold Leave.calls poolLog
  apply Run.collect
  intro i
  exact Run.query

theorem plain_run (v : Plain d) :
    Run (Leave.ordinary hp (primitives d)) f v
      (plainRun (rules hp) f v).2 (plainRun (rules hp) f v).1 := by
  have h : Run ((Leave.inspect hp d).pre Prod.fst measurable_fst)
      f v (Leave.selected hp f v.1) (poolLog v.1.1) :=
    (pool_run f v.1).map (hg := Leave.choose_m hp d)
  unfold Leave.selected Leave.choose Leave.values at h
  simp only [plainRun,rules]
  unfold Leave.ordinary
  rcases he : Leave.draw hp (f ∘ v.1.1) v.1.2 with _ | i | i
  · rw [he] at h
    apply h.bind
    exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ _ _ => rfl⟩
  · rw [he] at h
    apply h.bind
    exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ _ _ => rfl⟩
  · rw [he] at h
    apply h.bind
    let z := place v.1.1 i
    change Run (Leave.plainProgram (primitives d)) f (v.2,z,H f z)
      (success f (z,v.2)) (forward f z v.2)
    apply Run.map (y := output f (z,v.2))
    exact forward_run f (z,v.2)

theorem begin_run (v : Entry d) :
    Run (Start.beginTrial hp (primitives d)) f v (start (rules hp) f v).2
      (start (rules hp) f v).1 := by
  rcases v with v | (_ | ⟨k,w|w⟩)
  · exact plain_run f hp v
  · exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ _ _ => rfl⟩
  · exact reverse_start f hp k false w
  · exact reverse_start f hp k true w

end GaussianTilts.Paper.Balanced.Wrapper.Trace
