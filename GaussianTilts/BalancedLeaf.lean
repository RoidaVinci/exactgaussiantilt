module
public import GaussianTilts.BalancedScreenCode
public import GaussianTilts.BalancedReplay

@[expose] public section

/-! The reverse branch reports the reconstructed pool and the full score only when the selected mark was visited and the residual is positive. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical

def keep (f : E d → ℝ) (k : ℕ) (x : Scene d) := high f x.1 ∧ reach f x k
def notice (f : E d → ℝ) (k : ℕ) (x : Scene d) : Report d :=
  if keep f k x then .inr (x.1,H f x.1,output f x) else .inl ()

def direct (f : E d → ℝ) (k : ℕ) (x : Scene d) :=
  size fast k + screenFee f x + (if k = 0 then 0 else 48)

def cost (f : E d → ℝ) (k : ℕ) (x : Scene d) :=
  direct f k x + extraFee f x

theorem keep_meas (hf : Measurable f) (k : ℕ) :
    MeasurableSet {x | keep f k x} :=
  (measurable_fst (high_meas hf)).inter (reach_meas hf k)

theorem notice_meas (hf : Measurable f) (k : ℕ) : Measurable (notice f k) :=
  Measurable.ite (keep_meas hf k) (measurable_inr.comp (measurable_fst.prodMk
    (((H_meas hf).comp measurable_fst).prodMk (output_meas hf)))) measurable_const

theorem cost_meas (hf : Measurable f) (k : ℕ) : Measurable (cost f k) :=
  (((screenFee_meas hf).const_add (size fast k)).add_const _).add (extraFee_meas hf)

def give (u : (Machine d × ℝ) × Status) : Report d :=
  if u.2.2.2 then .inr (u.1.1.1.1,u.1.2,u.2.1) else .inl ()

theorem give_meas : Measurable (give (d := d)) :=
  Measurable.ite (measurable_snd.snd.snd (measurableSet_singleton true))
    (measurable_inr.comp (measurable_fst.fst.fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd.fst))) measurable_const

def finish (k : ℕ) : Program (Query d) (Machine d × (Unit ⊕ ℝ)) (Report d) :=
  Program.cases (Program.pure _ (fun _ => .inl ()) measurable_const)
    (((scan (marked k)).pre Prod.fst measurable_fst).map give give_meas)

def verify (k : ℕ) : Program (Query d) (Machine d) (Report d) :=
  (Screen.code.pre Prod.fst measurable_fst).bind (finish k)

def leaf (k : ℕ) (b : Bool) : Program (Query d) (Branch d k) (Report d) :=
  (prepareCode k b).bind ((verify k).pre Prod.snd measurable_snd)

variable (f : E d → ℝ) (k : ℕ) (x : Scene d)

theorem give_eq (w : Cache) (h : high f x.1) :
    give (((x,w),H f x.1),state (marked k) f x (length x)) = notice f k x := by
  simp only [give,notice,keep,h,true_and,seen_iff]
  simp only [state,partial_full]

theorem finish_runs {w : Cache} (hw : ready (marked k) f x w) :
    (finish k).RunsLE (f ∘ point) ((x,w),Screen.outcome f x) (notice f k x)
      ((if k = 0 then 0 else 48) + extraFee f x) := by
  rw [finish,Screen.outcome]
  by_cases h : high f x.1
  · rw [ite_eq_left h,← give_eq f k x w h]
    have he := scan_runs (marked k) f x hw
    have hp : ((scan (marked k)).pre Prod.fst measurable_fst).Runs
        (f ∘ point) ((x,w),H f x.1) (state (marked k) f x (length x)) (scanFee (marked k) f x) := he
    exact ((hp.map give_meas).cases_right _).le.mono (scanFee_le f x k)
  · rw [ite_eq_right h,notice,ite_eq_right (show ¬keep f k x from fun ht => h ht.1)]
    exact ⟨0,Nat.zero_le _,(Program.runs_pure _ _ measurable_const ((x,w),())).cases_left _⟩

theorem verify_runs {w : Cache} (hw : ready (marked k) f x w) :
    (verify k).RunsLE (f ∘ point) (x,w) (notice f k x)
      (screenFee f x + ((if k = 0 then 0 else 48) + extraFee f x)) := by
  have h : (Screen.code.pre Prod.fst measurable_fst).Runs
      (f ∘ point) (x,w) (Screen.outcome f x) (screenFee f x) :=
    Screen.code_runs f x
  exact h.le.bind (finish_runs f k x hw)

theorem leaf_runs (b : Bool) (u : Branch d k) :
    (leaf k b).RunsLE (f ∘ point) u (notice f k (promote f k b u))
      (cost f k (promote f k b u)) := by
  simp only [cost,direct,Nat.add_assoc]
  exact (prepareCode_runs f k b u).le.bind (q := (verify k).pre Prod.snd measurable_snd)
    (verify_runs f k _ (save_ready f k b u))

end GaussianTilts.Paper.Balanced.Wrapper
