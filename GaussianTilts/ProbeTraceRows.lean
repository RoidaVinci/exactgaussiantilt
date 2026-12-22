module

public import GaussianTilts.ProbeTraceRun

@[expose] public section

/-! The exact order of the projected rows, the cached row and pool screening. -/

open MeasureTheory ProbabilityTheory Classical
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

open Arc

set_option maxHeartbeats 650000

variable {d : ℕ} (f : E d → ℝ)

theorem one_run (i : ℕ) (j : Fin (size fast i)) (v : Panel d i) :
    Run (readOne i j) f v (probe fast f i v.1 (v.2 j)) (.single (request i j v)) :=
  (Run.query (f := f) (x := v) (ha := request_meas i j)).post
    (g := fun w => w / (width d i * √(size fast i : ℝ))) (hg := measurable_id.div_const _)

theorem row_run (i : ℕ) (v : Panel d i) :
    Run (readPanel i) f v (result f i v) (row i v) :=
  (Run.collectFin (P := readOne i) (v := fun j => probe fast f i v.1 (v.2 j))
    (logs := fun j => .single (request i j v)) (fun j => one_run f i j v)).post
      (hg := (PiLp.continuous_toLp 2 _).measurable)

variable (x : Scene d)

theorem path_eq (r : Route d) (i : ℕ) : path r i = Wrapper.path r i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [path,Wrapper.path,ih]

theorem panel_eq (i : ℕ) : panel x i = ordinaryPanel i x := by
  unfold panel
  rw [path_eq]
  rfl

theorem reach_eq (i : ℕ) : reached f x i = reach f x i := by
  unfold reached gate
  simp only [path_eq]
  rfl

theorem load_run (skip : Skip) {w : Cache} (hw : ready skip f x w) (s : Status) (i : ℕ) :
    Run (load skip i) f ((x,w),s) (Wrapper.entries f x i)
      (if skip i then .empty else row i (panel x i)) := by
  unfold load
  split
  · rename_i h
    rw [← hw i h]
    exact Run.pure
  · rw [panel_eq]
    exact row_run f i (ordinaryPanel i x)

theorem step_run (skip : Skip) {w : Cache} (hw : ready skip f x w) (i : ℕ) :
    Run (stepScan skip i) f ((x,w),state skip f x i) (state skip f x (i+1))
      (stage f x skip i) := by
  rw [stepScan,stage,reach_eq]
  by_cases hr : reach f x i
  · rw [ite_eq_left hr,← update_eq skip f x i hr w]
    apply Run.branch (by simp [active,state,hr])
    exact (load_run f x skip hw _ i).map (hg := update_meas skip i)
  · rw [ite_eq_right hr,← stopped_eq skip f x i hr]
    apply Run.other (by simp [active,state,hr])
    exact Run.pure

theorem scan_run (skip : Skip) {w : Cache} (hw : ready skip f x w) :
    Run (Wrapper.scan skip) f (x,w) (state skip f x (length x)) (scan f x skip) := by
  have h0 : state skip f x 0 = (0,true,false) := by
    simp [state,partialValue,reach_zero,seen]
  exact Run.loop (p := Program.pure _ (fun _ : Machine d => ((0,true,false) : Status))
    measurable_const) (step := stepScan skip) (x := (x,w)) (f := f)
    (v := state skip f x) (logs := stage f x skip) (l := .empty) (length x)
    (by rw [h0]; exact Run.pure) (fun i _ => step_run f x skip hw i)

theorem forward_run : Run scanForward f x (output f x) (forward f x.1 x.2) := by
  rw [← partial_full]
  apply Run.post (y := state (fun _ => false) f x (length x))
  exact scan_run f x (fun _ => false) (w := 0) (by simp [ready])

theorem screen_init : Run Screen.init f x (Screen.state f x 0) (.single (.inl x.1.1)) := by
  have he : Screen.state f x 0 = (f x.1.1,0) := by
    rw [Screen.state,subtotal_zero,min_eq_left]
    unfold limitSum
    positivity
  rw [he]
  exact (Run.query (f := f) (x := x) (ha := Screen.pointX_meas)).post
    (g := fun v => (v,(0:ℝ))) (hg := measurable_id.prodMk measurable_const)

theorem screen_step (n : ℕ) (hn : n < 16) :
    Run (Screen.ask n) f (x,Screen.state f x n) (Screen.state f x (n+1)) (check f x n) := by
  unfold Screen.ask
  change Run _ _ _ _ (if examine f x n then Log.single (.inl (x.1.2 (Wrapper.next x.2.1 n))) else .empty)
  by_cases h : examine f x n
  · rw [ite_eq_left h]
    have he : Screen.state f x (n+1) = Screen.add ((x,Screen.state f x n),
        f (point (Screen.pointY n (x,Screen.state f x n)))) := by
      simp only [Screen.state,subtotal_step f x hn,Screen.add,Screen.pointY,point,min_eq_left h.le]
    rw [he]
    apply Run.branch ((Screen.test f x n).mpr h)
    exact (Run.query (f := f) (x := (x,Screen.state f x n)) (ha := Screen.pointY_meas n)).map
      (hg := Screen.add_meas)
  · rw [ite_eq_right h]
    have h' := mt (examine_decreasing f x (Nat.le_succ n)) h
    have he : Screen.state f x (n+1) = Screen.state f x n := by
      rw [Screen.state,Screen.state,min_eq_right (le_of_not_gt h'),min_eq_right (le_of_not_gt h)]
    rw [he]
    apply Run.other (mt (Screen.test f x n).mp h)
    exact Run.pure

theorem screen_run : Run Screen.code f x (Screen.outcome f x) (screen f x) := by
  rw [← Screen.final_eq]
  exact (Run.loop (step := Screen.ask) (v := Screen.state f x) (logs := check f x) 16
    (screen_init f x) (screen_step f x)).post (hg := Screen.report_meas)

end GaussianTilts.Paper.Balanced.Wrapper.Trace
