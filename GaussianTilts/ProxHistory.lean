module

public import GaussianTilts.ProxUnit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d k : ℕ} {G b c : ℝ} {V : E d → ℝ} {P : Sampler d}

theorem mean_bm {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {p : Randomized d X Y} (U : Execution p V 1 c) {f : Y → ℝ} (hf : BM f) :
    BM (fun x => ∫ t, f (U.value x t) ∂seedLaw) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact ⟨meas_int _ (hf.meas.comp U.out_m),C,fun x =>
    abs_int_le (hf.comp (U.value_m x)) (fun _ => hC _)⟩

theorem prepend_m {X : Type} [MeasurableSpace X] {a b : X → E d} {p : X → History d k}
    (ha : Measurable a) (hb : Measurable b) (hp : Measurable p) :
    Measurable (fun z => prepend (a z) (b z) (p z)) := by
  refine ha.prodMk (Measurable.of_eval (fun i => ?_))
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hb.prodMk hp.fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp hp.snd

def empty (z : E d × ℝ) : History d 0 := (z.1,Fin.elim0)
def fresh (G : ℝ) (z : E d × ℝ) := shift G z.1 (gaussianDraw d z.2)

def record (z : ((E d × E d) × ℝ) × History d k) := prepend z.1.1.1 z.1.1.2 z.2

theorem empty_m : Measurable (empty (d := d)) := measurable_fst.prodMk measurable_const

theorem fresh_m (G : ℝ) : Measurable (fresh (d := d) G) := by
  unfold fresh shift
  fun_prop

theorem record_m : Measurable (record (d := d) (k := k)) :=
  prepend_m measurable_fst.fst.fst measurable_fst.fst.snd measurable_snd

variable {p : Randomized d (E d) (History d k)}

def rest (P : Sampler d) (G : ℝ) (p : Randomized d (E d) (History d k)) :
    Randomized d (E d × E d) (History d (k+1)) :=
  (link (adapt (conditionalProgram P G) Prod.snd measurable_snd)
    (adapt p Prod.snd measurable_snd)).map record record_m

def restExec (hG : 0 < G) (h : Lip G V) (hP : One P b) (U : Execution p V 1 c) :
    Execution (rest P G p) V 1 (b+c) :=
  (((conditionalExec hG h hP).pre measurable_snd).link
    (U.pre measurable_snd) le_rfl).map record_m

theorem rest_mean (hG : 0 < G) (h : Lip G V) (hP : One P b) (U : Execution p V 1 c)
    (x y : E d) {F : History d (k+1) → ℝ} (hF : BM F) :
    (∫ s, F ((restExec hG h hP U).value (x,y) s) ∂seedLaw) =
      ∫ u, ∫ t, F (prepend x y (U.value (shift G y u) t)) ∂seedLaw ∂tilt (weight G V y) := by
  have hf := hF.comp (prepend_m (k := k) (measurable_const (a := x))
    (measurable_const (a := y)) measurable_id)
  refine (((conditionalExec hG h hP).pre measurable_snd).link_mean
    (U.pre measurable_snd) le_rfl (x,y) hf).trans ?_
  exact conditional_mean hG h hP y (mean_bm U hf)

def histories (P : Sampler d) (G : ℝ) : ∀ k, Randomized d (E d) (History d k)
  | 0 => Program.pure _ empty empty_m
  | k+1 => link (Program.pure _ (fresh G) (fresh_m G)) (rest P G (histories P G k))

def historiesExec (hG : 0 < G) (h : Lip G V) (hP : One P b) (k : ℕ) :
    Execution (histories P G k) V 1 (k*b) :=
  Nat.rec (motive := fun n => Execution (histories P G n) V 1 (n*b))
    ((Execution.pure V le_rfl empty_m).relax (by simp))
    (fun n U => ((Execution.pure V le_rfl (fresh_m G)).link
      (restExec hG h hP U) le_rfl).relax (by rw [Nat.cast_succ]; linarith)) k

end GaussianTilts.Paper.Prox
