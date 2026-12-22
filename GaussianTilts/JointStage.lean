module

public import GaussianTilts.JointLabel
public import GaussianTilts.JointError

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {l L : ℝ}

def selectPoint (s : Input d) : Position d := (s.1,s.2.2)
theorem select_m : Measurable (selectPoint (d := d)) := measurable_fst.prodMk measurable_snd.snd

def markPoint (s : Input d × Space d) : Position d := (s.1.1,s.2)
theorem mark_m : Measurable (markPoint (d := d)) := measurable_fst.fst.prodMk measurable_snd

def finish (z : ((Input d × Space d) × ℝ) × Flag d) : State d :=
  resolve z.1.1.1.2 z.1.1.2 z.2

theorem finish_m : Measurable (finish (d := d)) :=
  resolve_m measurable_fst.fst.fst.snd measurable_fst.fst.snd measurable_snd

def markProgram (d : ℕ) : Randomized d (Input d × Space d) (State d) :=
  (adapt (flagProgram d) markPoint mark_m).map finish finish_m

def markExec (hf : Measurable f) : Execution (markProgram d) f 1 1 :=
  ((flagExec hf).pre mark_m).map finish_m

theorem mark_moment (hf : Measurable f) (l : ℝ) : Moment (markExec hf) l l :=
  ((flag_moment hf l).pre mark_m).map finish_m

namespace Source
variable (S : Source d l) (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f)

def stage (L : ℝ) (k : ℕ) : Randomized d (Input d) (State d) :=
  link (adapt (S.moves L k) selectPoint select_m) (markProgram d)

def stageCost (k : ℕ) := S.moveCost k + 1

def stageExec (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f) (k : ℕ) :
    Execution (S.stage L k) f 1 (S.stageCost k) :=
  ((S.movesExec hL hf k).pre select_m).link (markExec hf.1) le_rfl

theorem stage_moment (k : ℕ) : Moment (S.stageExec hL hf k) l (k+l) :=
  ((S.moves_moment hL hf k).pre select_m).link (mark_moment hf.1 l)

theorem stage_mean (k : ℕ) (a : ℝ) (j : ℕ) (x : Space d) {w : State d → ℝ} (hw : BM w) :
    (∫ t, w ((S.stageExec hL hf k).value (a,j+1,x) t) ∂seedLaw) =
      transition f L a k (∫ z, w (j+1,z) ∂gaussian d) (fun z => w (j,z)) x := by
  refine (((S.movesExec hL hf k).pre select_m).link_mean (markExec hf.1) le_rfl
    (a,j+1,x) hw).trans ?_
  let c := ∫ z, w (j+1,z) ∂gaussian d
  let v := fun z => w (j,z)
  have hv : BM v := hw.comp (measurable_const.prodMk measurable_id)
  refine Eq.trans ?_ (S.moves_mean hL hf k a x (combine_bm hf.1 a c hv))
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  let y := (S.movesExec hL hf k).value (a,x) s
  change (∫ t, w (resolve (j+1,x) y ((flagExec hf.1).value (a,y) t)) ∂seedLaw) =
    combine f a c v y
  rw [combine_alt]
  exact flag_resolve hf.1 a j x y hw

theorem stage_zero (k : ℕ) (a : ℝ) (x : Space d) (t : ℝ) :
    (S.stageExec hL hf k).value (a,0,x) t = (0,x) := rfl

end Source

end GaussianTilts.Joint
