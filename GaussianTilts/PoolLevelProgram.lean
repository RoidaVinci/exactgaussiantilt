module

public import GaussianTilts.PoolCharges

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

abbrev Mark (d : ℕ) := Pool d × ℝ × ℝ

namespace Play

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

abbrev Input (d : ℕ) (F : Type) (p : Plan) (j : ℕ) := Mark d × p.Board j F
abbrev Stage (d : ℕ) (F : Type) (p : Plan) (j : ℕ) := Input d F p j × ℝ

def amount (h : ℝ) := max (exp h - exp 4.25) 0
theorem amount_m : Measurable amount := (measurable_id.exp.sub measurable_const).max measurable_const

def other (p : Plan) (j : ℕ) (D : Routines d F R) : Program (Query d) (Input d F p j) ℝ :=
  if j=0 then Program.pure _ (fun x => x.1.2.2) measurable_fst.snd.snd
  else D.forward.pre (fun x => (x.1.1,x.2.1.1)) (measurable_fst.fst.prodMk measurable_snd.fst.fst)

def more (p : Plan) (j : ℕ) (D : Routines d F R) :
    Program (Query d) (Stage d F p j) (p.Scores j) :=
  Program.collect fun i => D.forward.pre (fun x => (x.1.1.1,x.1.2.1.2 i))
    (measurable_fst.fst.fst.prodMk ((measurable_pi_apply i).comp measurable_fst.snd.fst.snd))

def live (d : ℕ) (F : Type) (p : Plan) (j : ℕ) :=
  {x : Stage d F p j | (x.1.2.2.1:ℝ) ≤ p.keep j (amount x.1.1.2.1) x.1.1.2.2 x.2}

theorem live_m (d : ℕ) (F : Type) [MeasurableSpace F] (p : Plan) (j : ℕ) :
    MeasurableSet (live d F p j) :=
  measurableSet_le (measurable_subtypeVal.comp measurable_fst.snd.snd.fst)
    (p.keep_m _ (amount_m.comp measurable_fst.fst.snd.fst) measurable_fst.fst.snd.snd
      measurable_snd)

def verdict (hp : p.Valid) (j : ℕ) (x : Stage d F p j × p.Scores j) : Bool :=
  decide ((x.1.1.2.2.2:ℝ) ≤ hp.finish (amount x.1.1.1.2.1) j
    (hp.fill j x.1.1.1.2.2 x.1.2 x.2))

theorem verdict_m (hp : p.Valid) (j : ℕ) :
    Measurable (verdict (d:=d) (F:=F) hp j) := by
  have h : MeasurableSet {x : Stage d F p j × p.Scores j |
      (x.1.1.2.2.2:ℝ) ≤ hp.finish (amount x.1.1.1.2.1) j (hp.fill j x.1.1.1.2.2 x.1.2 x.2)} :=
    measurableSet_le (measurable_subtypeVal.comp measurable_fst.fst.snd.snd.snd)
      (hp.finish_m (amount_m.comp measurable_fst.fst.fst.snd.fst)
        (hp.fill_m measurable_fst.fst.fst.snd.snd measurable_fst.snd measurable_snd))
  apply measurable_to_bool
  change MeasurableSet {x : Stage d F p j × p.Scores j | verdict hp j x = true}
  simpa only [verdict,decide_eq_true_eq] using h

def complete (hp : p.Valid) (j : ℕ) (D : Routines d F R) :=
  (more p j D).map _ (verdict_m hp j)

def stop (d : ℕ) (F : Type) [MeasurableSpace F] (p : Plan) (j : ℕ) :
    Program (Query d) (Stage d F p j) Bool := Program.pure _ (fun _ => false) measurable_const

def attempt (hp : p.Valid) (j : ℕ) (D : Routines d F R) :=
  (other p j D).bind
    (Program.branch _ (live_m d F p j) (complete hp j D) (stop d F p j))

def value (p : Plan) (j : ℕ) (M : Data d F R) (x : Input d F p j) :=
  if j=0 then x.1.2.2 else M.S x.1.1 x.2.1.1

theorem other_run (h : Implements D f M μ ν) (x : Input d F p j) :
    (other p j D).RunsLE (f ∘ point) x (value p j M x) (Plan.one j (M.c x.1.1 x.2.1.1)) := by
  unfold other value Plan.one
  by_cases hj : j=0
  · rw [ite_eq_left hj,ite_eq_left hj,ite_eq_left hj]
    exact (Program.runs_pure _ _ _ _).le
  · rw [ite_eq_right hj,ite_eq_right hj,ite_eq_right hj]
    exact Program.RunsLE.pre _ (h.forward _ _)

theorem more_run (h : Implements D f M μ ν) (x : Stage d F p j) :
    (more p j D).RunsLE (f ∘ point) x (p.sample j (M.S x.1.1.1) x.1.2.1.2)
      (p.allCost j (M.c x.1.1.1) x.1.2.1.2) :=
  Program.runsLE_collect fun i => Program.RunsLE.pre _
    (h.forward x.1.1.1 (x.1.2.1.2 i))

theorem live_iff (M : Data d F R) (x : Input d F p j) :
    (x,value p j M x) ∈ live d F p j ↔
      p.pass j (amount x.1.2.1) x.1.2.2 (M.S x.1.1) x.2 := by
  cases j with
  | zero => simp [live,Plan.pass,Plan.keep]
  | succ j => simp [live,Plan.pass,value]

theorem stored (hp : p.Valid) (M : Data d F R) (x : Input d F p j) (s : p.Scores j) :
    hp.fill j x.1.2.2 (value p j M x) s = hp.fill j x.1.2.2 (M.S x.1.1 x.2.1.1) s := by
  cases j with
  | zero => exact hp.fill_zero _ _ _ _
  | succ j => simp [value]

def result (hp : p.Valid) (j : ℕ) (M : Data d F R) (x : Input d F p j) : Bool := by
  classical
  exact if hp.win j (amount x.1.2.1) x.1.2.2 (M.S x.1.1) x.2 then true else false

def cost (p : Plan) (j : ℕ) (M : Data d F R) (x : Input d F p j) :=
  p.work j (amount x.1.2.1) x.1.2.2 (M.S x.1.1) (M.c x.1.1) x.2

theorem result_eq (hp : p.Valid) (j : ℕ) (M : Data d F R) (x : Input d F p j) :
    result hp j M x = true ↔ hp.win j (amount x.1.2.1) x.1.2.2 (M.S x.1.1) x.2 := by
  simp [result]

theorem result_m (hp : p.Valid) (j : ℕ) (M : Data d F R) : Measurable (result hp j M) := by
  apply measurable_to_bool
  change MeasurableSet {x | result hp j M x = true}
  simp only [result_eq]
  exact hp.win_m (amount_m.comp measurable_fst.snd.fst) measurable_fst.snd.snd
    (M.measurableS.comp (measurable_fst.fst.fst.prodMk measurable_snd)) measurable_snd

theorem cost_m (p : Plan) (j : ℕ) (M : Data d F R) : Measurable (cost p j M) :=
  Plan.work_m (amount_m.comp measurable_fst.snd.fst) measurable_fst.snd.snd
    (M.measurableS.comp (measurable_fst.fst.fst.prodMk measurable_snd))
    (M.measurableC.comp (measurable_fst.fst.fst.prodMk measurable_snd)) measurable_snd

theorem attempt_run (hp : p.Valid) (h : Implements D f M μ ν) (x : Input d F p j) :
    (attempt hp j D).RunsLE (f ∘ point) x (result hp j M x) (cost p j M x) := by
  refine (other_run h x).bind ?_
  change (Program.branch _ (live_m d F p j) (complete hp j D)
    (stop d F p j)).RunsLE (f ∘ point) (x,value p j M x) (result hp j M x)
      (p.upgrade j (amount x.1.2.1) x.1.2.2 (M.S x.1.1) (M.c x.1.1) x.2)
  by_cases he : p.pass j (amount x.1.2.1) x.1.2.2 (M.S x.1.1) x.2
  · have hr := (more_run h (x,value p j M x)).map (verdict_m hp j)
    have hv : verdict hp j ((x,value p j M x),p.sample j (M.S x.1.1) x.2.1.2) =
        result hp j M x := by
      rw [Bool.eq_iff_iff,result_eq]
      simp [verdict,Plan.Valid.win,he,stored hp M x]
    rw [hv] at hr
    obtain ⟨n,hn,hr⟩ := hr
    rw [Plan.upgrade,indicator_of_mem he]
    exact ⟨n,hn,hr.branch_true _ _ ((live_iff M x).mpr he)⟩
  · have hf : result hp j M x = false := by simp [result,Plan.Valid.win,he]
    rw [hf]
    exact ⟨0,Nat.zero_le _,Program.Runs.branch_false _ _ ((live_iff M x).not.mpr he)
      (Program.runs_pure _ _ _ _)⟩

end Play

end GaussianTilts.Paper.Balanced.Wrapper
