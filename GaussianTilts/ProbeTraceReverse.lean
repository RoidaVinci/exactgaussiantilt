module

public import GaussianTilts.ProbeTraceRows

@[expose] public section

/-! Reverse reconstruction and the screening pass through the restored pool. -/

open MeasureTheory ProbabilityTheory Classical
open scoped GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

open Arc

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {p : Plan} {d : ℕ}

def rules (hp : p.Valid) : Rules := ⟨p.n,p.W,Leave.draw hp,p.keep,selectSign⟩

theorem rules_valid (hp : p.Valid) : (rules hp).Valid :=
  ⟨hp.n,hp.pos,hp.summable,fun n l => ⟨selectSign_meas n l,selectSign_law l⟩⟩

variable (f : E d → ℝ)

theorem Run.pre {X Y W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    {P : Program (Query d) X Y} {g : W → X} {w : W} {y : Y} {l : Log d}
    (hg : Measurable g) (h : Run P f (g w) y l) : Run (P.pre g hg) f w y l := h

theorem initial_eq (k : ℕ) (u : Branch d k) : initial k u = markedPanel k u := by
  unfold initial
  rw [path_eq]
  rfl

theorem restore_eq (hp : p.Valid) (k : ℕ) (b : Bool) (u : Branch d k) :
    restore (rules hp) f k b u = promote f k b u := by
  have he : levelTilt k b = tilt k b := by cases k <;> cases b <;> rfl
  unfold restore
  simp only [initial_eq,he,path_eq]
  rfl

theorem prepared (k : ℕ) (b : Bool) (u : Branch d k) :
    Run (prepareCode k b) f u (promote f k b u,save k (paid f k u.1)) (row k (initial k u)) := by
  rw [initial_eq]
  apply Run.map (y := paid f k u.1)
  exact row_run f k (markedPanel k u)

theorem replay_run (k : ℕ) (x : Scene d) {w : Cache} (hw : ready (Wrapper.marked k) f x w) :
    Run (Wrapper.finish k) f ((x,w),Screen.outcome f x) (notice f k x) (replay f k x) := by
  unfold Screen.outcome
  change Run _ _ _ _ (if high f x.1 then scan f x (Wrapper.marked k) else .empty)
  by_cases h : high f x.1
  · rw [ite_eq_left h,ite_eq_left h,← give_eq f k x w h]
    have ht : Run ((Wrapper.scan (Wrapper.marked k)).pre Prod.fst measurable_fst)
        f ((x,w),H f x.1) (state (Wrapper.marked k) f x (length x))
        (scan f x (Wrapper.marked k)) := by
      apply Run.pre
      exact scan_run f x (Wrapper.marked k) hw
    exact ht.map (hg := give_meas)
  · rw [ite_eq_right h,ite_eq_right h,notice,ite_eq_right (show ¬keep f k x from fun ht => h ht.1)]
    exact Run.pure (g := fun _ : Machine d × Unit => (.inl () : Report d)) (hg := measurable_const)
      (x := ((x,w),()))

theorem verify_run (k : ℕ) (x : Scene d) {w : Cache} (hw : ready (Wrapper.marked k) f x w) :
    Run (verify k) f (x,w) (notice f k x) (.append (screen f x) (replay f k x)) := by
  apply Run.bind (y := Screen.outcome f x)
  · exact screen_run f x
  · exact replay_run f k x hw

theorem leaf_run (k : ℕ) (b : Bool) (u : Branch d k) :
    Run (Wrapper.leaf k b) f u (notice f k (promote f k b u))
      (.append (row k (initial k u)) (.append (screen f (promote f k b u))
        (replay f k (promote f k b u)))) :=
  (prepared f k b u).bind (q := (verify k).pre Prod.snd measurable_snd)
    (verify_run f k _ (save_ready f k b u))

theorem reverse_start (hp : p.Valid) (k : ℕ) (b : Bool) (u : Branch d k) :
    Run (Start.beginTrial hp (primitives d)) f (.inr (Wrapper.put k b u))
      (markedRun (rules hp) f k b u).2 (markedRun (rules hp) f k b u).1 := by
  have h : (markedRun (rules hp) f k b u).2 =
      Start.fromReverse (notice f k (promote f k b u)) := by
    simp only [markedRun,restore_eq,reach_eq]
    by_cases hk : 4.25 < gap f (promote f k b u).1.1 (promote f k b u).1.2 ∧
        reach f (promote f k b u) k
    · rw [ite_eq_left hk,notice,ite_eq_left (show keep f k (promote f k b u) from hk)]
      rfl
    · rw [ite_eq_right hk,notice,ite_eq_right (show ¬keep f k (promote f k b u) from hk)]
      rfl
  rw [h]
  simp only [markedRun,restore_eq]
  cases b
  · exact (leaf_run f k false u).post (hg := Start.fromReverse_m d)
  · exact (leaf_run f k true u).post (hg := Start.fromReverse_m d)

end GaussianTilts.Paper.Balanced.Wrapper.Trace
