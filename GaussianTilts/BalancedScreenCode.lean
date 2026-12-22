module
public import GaussianTilts.BalancedScreen

@[expose] public section

/-! The screening program compares the running unnormalized sum directly with the cutoff. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

namespace Screen

abbrev Entry (d : ℕ) := Scene d × ℝ × ℝ

def pointX (x : Scene d) : Query d := .inl x.1.1
def pointY (i : ℕ) (t : Entry d) : Query d :=
  .inl (t.1.1.2 (next t.1.2.1 i))

theorem pointX_meas : Measurable (pointX (d := d)) :=
  measurable_inl.comp measurable_fst.fst

theorem pointY_meas (i : ℕ) : Measurable (pointY (d := d) i) := by
  refine measurable_inl.comp ?_
  exact switch (j := fun t : Entry d => t.1.2.1)
    (F := fun a t => t.1.1.2 (next a i)) measurable_fst.snd.fst
    (fun a => (measurable_pi_apply _).comp measurable_fst.fst.snd)

def init : Program (Query d) (Scene d) (ℝ × ℝ) :=
  (Program.query pointX pointX_meas).post (fun v => (v,0))
    (measurable_id.prodMk measurable_const)

def add (p : Entry d × ℝ) :=
  (p.1.2.1,min (p.1.2.2 + exp p.2) (limitSum p.1.2.1))

theorem add_meas : Measurable (add (d := d)) := by
  unfold add limitSum
  fun_prop

def waiting := {p : Entry d | p.2.2 < limitSum p.2.1}

theorem waiting_meas : MeasurableSet (waiting (d := d)) := by
  exact measurableSet_lt measurable_snd.snd
    ((show Measurable limitSum by unfold limitSum; fun_prop).comp measurable_snd.fst)

def ask (i : ℕ) : Program (Query d) (Entry d) (ℝ × ℝ) :=
  Program.branch waiting waiting_meas
    ((Program.query (pointY i) (pointY_meas i)).map add add_meas)
    (Program.pure _ Prod.snd measurable_snd)

def report (p : ℝ × ℝ) : Unit ⊕ ℝ :=
  if p.2 < limitSum p.1 then .inr (p.1-log (p.2/16)) else .inl ()

theorem report_meas : Measurable report := by
  unfold report limitSum
  apply Measurable.ite (measurableSet_lt measurable_snd (by fun_prop)) <;> fun_prop

def code : Program (Query d) (Scene d) (Unit ⊕ ℝ) :=
  (Program.loop init ask 16).post report report_meas

variable (f : E d → ℝ) (x : Scene d)

def state (n : ℕ) := (f x.1.1,min (subtotal f x.1 x.2.1 n) (limitSum (f x.1.1)))

theorem init_runs : (init (d := d)).Runs (f ∘ point) x (state f x 0) 1 := by
  have he : state f x 0 = (f x.1.1,0) := by
    rw [state,subtotal_zero,min_eq_left]
    unfold limitSum; positivity
  rw [he]
  exact (Program.runs_query (f ∘ point) pointX_meas x).post
    (g := fun v => (v,(0:ℝ))) (measurable_id.prodMk measurable_const)

theorem test (n : ℕ) : (x,state f x n) ∈ waiting ↔ examine f x n := by
  simp [waiting,state,min_lt_iff,examine]

theorem ask_runs (n : ℕ) (hn : n < 16) :
    (ask n).Runs (f ∘ point) (x,state f x n) (state f x (n+1))
      (if examine f x n then 1 else 0) := by
  unfold ask
  by_cases h : examine f x n
  · rw [ite_eq_left h]
    have he : state f x (n+1) =
        add ((x,state f x n),f (point (pointY n (x,state f x n)))) := by
      simp only [state,subtotal_step f x hn,add,pointY,point,min_eq_left h.le]
    rw [he]
    exact ((Program.runs_query (f ∘ point) (pointY_meas n) (x,state f x n)).map
      add_meas).branch_true waiting_meas _ ((test f x n).mpr h)
  · rw [ite_eq_right h]
    have h' := mt (examine_decreasing f x (Nat.le_succ n)) h
    have he : state f x (n+1) = state f x n := by
      rw [state,state,min_eq_right (le_of_not_gt h'),min_eq_right (le_of_not_gt h)]
    rw [he]
    exact (Program.runs_pure _ _ measurable_snd _).branch_false waiting_meas _
      (mt (test f x n).mp h)

def outcome : Unit ⊕ ℝ := if high f x.1 then .inr (H f x.1) else .inl ()

theorem final_eq : report (state f x 16) = outcome f x := by
  rw [report,outcome]
  by_cases h : examine f x 16
  · rw [ite_eq_left ((examine_last f x).mp h)]
    simp only [state,min_eq_left h.le,ite_eq_left h,total_eq f x]
    rfl
  · rw [ite_eq_right (mt (examine_last f x).mpr h)]
    simp only [state,min_eq_right (le_of_not_gt h),lt_self_iff_false,ite_false]

theorem code_runs :
    code.Runs (f ∘ point) x (outcome f x) (screenFee f x) := by
  rw [← final_eq]
  exact (Program.runs_loop 16 (init_runs f x) (ask_runs f x)).post report_meas

end Screen

end GaussianTilts.Paper.Balanced.Wrapper
