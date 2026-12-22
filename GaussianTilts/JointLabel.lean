module

public import GaussianTilts.JointWalk

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {l : ℝ}

abbrev Flag (d : ℕ) := Bool × Space d
abbrev State (d : ℕ) := ℕ × Space d
abbrev Input (d : ℕ) := ℝ × State d

def refresh (z : (Position d × Bool) × ℝ) : Flag d := (z.1.2,gaussianDraw d z.2)

@[fun_prop] theorem refresh_m : Measurable (refresh (d := d)) :=
  measurable_fst.snd.prodMk ((gaussianDraw_m _).comp measurable_snd)

def flagProgram (d : ℕ) : Randomized d (Position d) (Flag d) :=
  link (tossProgram d) (Program.pure _ refresh refresh_m)

def flagExec (hf : Measurable f) : Execution (flagProgram d) f 1 1 :=
  ((tossExecution hf le_rfl).link (Execution.pure f le_rfl refresh_m) le_rfl).relax
    (add_zero _).le

theorem flag_moment (hf : Measurable f) (l : ℝ) : Moment (flagExec hf) l l := by
  have h : Moment (tossExecution hf le_rfl) l l := by
    intro x
    change (∫⁻ _ : ℝ, toll l 1 ∂seedLaw) ≤ _
    simp [toll]
  exact ((h.link (Moment.pure f l refresh_m)).relax (add_zero _).le).mono (add_zero _).le

theorem bool_integral (hf : Measurable f) (a : ℝ) (y : Space d) (g : Bool → ℝ) :
    (∫ t, g ((tossExecution hf le_rfl).value (a,y) t) ∂seedLaw) =
      label f a y * g true + (1-label f a y) * g false := by
  have he (b : Bool) : g b = bit b * (g true - g false) + g false := by
    cases b <;> simp [bit]
  let p := (tossExecution hf le_rfl).value (a,y)
  have hb := bit_bm.comp ((tossExecution hf le_rfl).value_m (a,y))
  change (∫ t, g (p t) ∂seedLaw) = _
  simp_rw [show ∀ t, g (p t) = bit (p t)*(g true-g false) + g false from fun t => he _]
  rw [integral_add ((hb.int _).mul_const _) (integrable_const _),
    integral_mul_const,integral_const,probReal_univ,one_smul]
  rw [toss_mean]
  ring

theorem flag_mean (hf : Measurable f) (a : ℝ) (y : Space d) {g : Flag d → ℝ} (hg : BM g) :
    (∫ t, g ((flagExec hf).value (a,y) t) ∂seedLaw) =
      label f a y * (∫ z, g (true,z) ∂gaussian d) +
        (1-label f a y) * (∫ z, g (false,z) ∂gaussian d) := by
  refine ((tossExecution hf le_rfl).link_mean (Execution.pure f le_rfl refresh_m) le_rfl
    (a,y) hg).trans ?_
  have h (b : Bool) : (∫ t, g (b,gaussianDraw d t) ∂seedLaw) = ∫ z, g (b,z) ∂gaussian d :=
    gaussianDraw_integral (v := fun z => g (b,z)) (hg.meas.comp
      (measurable_const.prodMk measurable_id))
  change (∫ s, ∫ t, g ((tossExecution hf le_rfl).value (a,y) s,gaussianDraw d t)
    ∂seedLaw ∂seedLaw) = _
  simp_rw [h]
  exact bool_integral hf a y (fun b => ∫ z, g (b,z) ∂gaussian d)

/-- The visit counter is absorbing at zero. A failed label restarts
from an independent Gaussian, leaving the counter unchanged. -/
def resolve (s : State d) (y : Space d) (u : Flag d) : State d :=
  if s.1 = 0 then s else if u.1 then (s.1 - 1,y) else (s.1,u.2)

theorem resolve_m {X : Type} [MeasurableSpace X] {s : X → State d}
    {y : X → Space d} {u : X → Flag d}
    (hs : Measurable s) (hy : Measurable y) (hu : Measurable u) :
    Measurable (fun z => resolve (s z) (y z) (u z)) := by
  unfold resolve
  exact Measurable.ite (measurableSet_eq_fun hs.fst measurable_const) hs
    (Measurable.ite (measurableSet_eq_fun hu.fst measurable_const)
      ((hs.fst.sub measurable_const).prodMk hy) (hs.fst.prodMk hu.snd))

theorem flag_resolve (hf : Measurable f) (a : ℝ) (j : ℕ) (x y : Space d)
    {w : State d → ℝ} (hw : BM w) :
    (∫ t, w (resolve (j+1,x) y ((flagExec hf).value (a,y) t)) ∂seedLaw) =
      label f a y * w (j,y) + (1-label f a y)*(∫ z, w (j+1,z) ∂gaussian d) := by
  have h : BM (fun u => w (resolve (j+1,x) y u)) :=
    hw.comp (resolve_m measurable_const measurable_const measurable_id)
  simpa [resolve] using flag_mean hf a y h

end GaussianTilts.Joint
