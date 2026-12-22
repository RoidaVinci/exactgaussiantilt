module
public import GaussianTilts.BalancedProbe

@[expose] public section

/-! Program for a stopped forward score. The same scan serves as the reverse verification pass, reusing the already paid marked row and recording whether it was reached. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical

abbrev Cache := ∀ i, Row i
abbrev Machine (d : ℕ) := Scene d × Cache
abbrev Status := ℝ × Bool × Bool
abbrev Input (d : ℕ) := Machine d × Status
abbrev Skip := ℕ → Bool

variable (skip : Skip)

def load (i : ℕ) : Program (Query d) (Input d) (Row i) :=
  if skip i then
    Program.pure _ (fun u => u.1.2 i) ((measurable_pi_apply i).comp measurable_fst.snd)
  else (ordinaryRead i).pre (fun u => u.1.1) measurable_fst.fst

def update (i : ℕ) (u : Input d × Row i) : Status :=
  let x := u.1.1.1
  let ε := (current x i).1
  let r := u.1.2
  (r.1 + payment fast i ε u.2,
    if passes fast (radius (track x)) i (statistic ε u.2) then true else false,
    r.2.2 || skip i)

theorem update_meas (i : ℕ) : Measurable (update (d := d) skip i) := by
  have hx : Measurable (fun u : Input d × Row i => u.1.1.1) := measurable_fst.fst.fst
  have hε := (current_meas i).fst.comp hx
  refine (measurable_fst.snd.fst.add (payment_map fast i hε measurable_snd)).prodMk
    (Measurable.prodMk ?_ ?_)
  · have hm := passes_set (P := fast) (track_meas.comp hx) i (statistic_map hε measurable_snd)
    exact Measurable.ite hm measurable_const measurable_const
  · exact (measurable_of_countable (fun b : Bool => b || skip i)).comp measurable_fst.snd.snd.snd

def active (d : ℕ) := {u : Input d | u.2.2.1 = true}

theorem active_meas : MeasurableSet (active d) :=
  measurable_snd.snd.fst (measurableSet_singleton true)

def stepScan (i : ℕ) : Program (Query d) (Input d) Status :=
  Program.branch (active d) active_meas
    ((load skip i).map (update skip i) (update_meas skip i))
    (Program.pure _ Prod.snd measurable_snd)

def scan : Program (Query d) (Machine d) Status :=
  Program.loopN (Program.pure _ (fun _ => (0,true,false)) measurable_const)
    (stepScan skip) (fun u => length u.1) (length_meas.comp measurable_fst)

variable (f : E d → ℝ) (x : Scene d)

def seen : ℕ → Bool
  | 0 => false
  | i+1 => if reach f x i then seen i || skip i else seen i

def state (i : ℕ) : Status :=
  (partialValue f x i,(if reach f x i then true else false),seen skip f x i)

def billed (i : ℕ) :=
  if reach f x i then (if skip i then 0 else size fast i) else 0

def scanFee := ∑ i ∈ Finset.range (length x), billed skip f x i

def ready (w : Cache) := ∀ i, skip i = true → w i = entries f x i

theorem load_runs {w : Cache} (hw : ready skip f x w) (s : Status) (i : ℕ) :
    (load skip i).Runs (f ∘ point) ((x,w),s) (entries f x i)
      (if skip i then 0 else size fast i) := by
  unfold load
  split
  · rename_i h
    rw [← hw i h]
    exact Program.runs_pure _ _ _ _
  · exact ordinaryRead_runs f i x

theorem update_eq (i : ℕ) (hr : reach f x i) (w : Cache) :
    update skip i (((x,w),state skip f x i),entries f x i) = state skip f x (i+1) := by
  simp only [update,state,partialValue,Finset.sum_range_succ,reach_step,seen,
    hr,ite_true,true_and,value,trigger,testStat]

theorem stopped_eq (i : ℕ) (hr : ¬reach f x i) :
    state skip f x i = state skip f x (i+1) := by
  simp [state,partialValue,Finset.sum_range_succ,reach_step,seen,hr]

theorem stepScan_runs {w : Cache} (hw : ready skip f x w) (i : ℕ) :
    (stepScan skip i).Runs (f ∘ point) ((x,w),state skip f x i)
      (state skip f x (i+1)) (billed skip f x i) := by
  rw [stepScan,billed]
  by_cases hr : reach f x i
  · rw [ite_eq_left hr,← update_eq skip f x i hr w]
    exact ((load_runs skip f x hw _ i).map (update_meas skip i)).branch_true
      active_meas _ (by simp [active,state,hr])
  · rw [ite_eq_right hr,← stopped_eq skip f x i hr]
    exact (Program.runs_pure _ _ measurable_snd _).branch_false active_meas _
      (by simp [active,state,hr])

theorem scan_runs {w : Cache} (hw : ready skip f x w) :
    (scan skip).Runs (f ∘ point) (x,w) (state skip f x (length x)) (scanFee skip f x) := by
  have h0 : state skip f x 0 = (0,true,false) := by
    simp [state,partialValue,reach_zero,seen]
  have h := Program.runs_loopN
    (init := Program.pure (Query d) (fun _ : Machine d => ((0,true,false) : Status)) measurable_const)
    (step := stepScan skip) (length := fun u => length u.1) (x := (x,w)) (f := f ∘ point)
    (length_meas.comp measurable_fst) (y := state skip f x) (w := billed skip f x) (a := 0)
    (by rw [h0]; exact Program.runs_pure _ _ _ _) (fun i _ => stepScan_runs skip f x hw i)
  rw [Nat.zero_add] at h
  exact h

def scanForward : Program (Query d) (Scene d) ℝ :=
  ((scan fun _ => false).pre (fun y => (y,0)) (measurable_id.prodMk measurable_const)).post
    Prod.fst measurable_fst

theorem scanForward_runs :
    (scanForward (d := d)).Runs (f ∘ point) x (output f x) (fee f x) := by
  have he : scanFee (fun _ => false) f x = fee f x := by simp [scanFee,billed,fee]
  rw [← partial_full,← he]
  exact (scan_runs (fun _ => false) f x (w := 0) (by simp [ready])).post measurable_fst

end GaussianTilts.Paper.Balanced.Wrapper
