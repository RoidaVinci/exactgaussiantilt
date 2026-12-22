module

public import GaussianTilts.JointStage

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {l L : ℝ}

def renew (s : Input d × State d) : Input d := (s.1.1,s.2)

theorem renew_m : Measurable (renew (d := d)) := measurable_fst.fst.prodMk measurable_snd

namespace Source
variable (S : Source d l) (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f)

def loop (L : ℝ) (k : ℕ) : ℕ → Randomized d (Input d) (Space d)
  | 0 => Program.pure _ (fun z => z.1.2.2) measurable_fst.snd.snd
  | t+1 => link (S.stage L k) (adapt (loop L k t) renew renew_m)

def loopCost (k t : ℕ) := (t:ℝ) * S.stageCost k

def loopExec (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f) (k t : ℕ) :
    Execution (S.loop L k t) f 1 (S.loopCost k t) :=
  Nat.rec (motive := fun t => Execution (S.loop L k t) f 1 (S.loopCost k t))
    ((Execution.pure f le_rfl (Y := Space d) (X := Input d) measurable_fst.snd.snd).relax
      (by simp [loopCost]))
    (fun t U => ((S.stageExec hL hf k).link (U.pre renew_m) le_rfl).relax
      (D := S.loopCost k (t+1))
      (by rw [loopCost,loopCost,Nat.cast_succ,add_mul,one_mul,add_comm])) t

theorem loop_moment (k t : ℕ) : Moment (S.loopExec hL hf k t) l ((t:ℝ)*(k+l)) := by
  induction t with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact (Moment.pure f l (Y := Space d) (X := Input d) measurable_fst.snd.snd).relax
      (D := S.loopCost k 0) (by simp [loopCost])
  | succ t ih =>
    have h := (S.stage_moment hL hf k).link (ih.pre renew_m)
    exact (h.relax (D := S.loopCost k (t+1))
      (by rw [loopCost,loopCost,Nat.cast_succ,add_mul,one_mul,add_comm])).mono
        (by rw [Nat.cast_succ,add_mul,one_mul,add_comm])

theorem loop_mean {k : ℕ} {a : ℝ} (h : Good f L a k)
    {v : Space d → ℝ} (hv : BM v) (hb : ∀ x, |v x| ≤ 1)
    (t j : ℕ) (x : Space d) :
    (∫ u, v ((S.loopExec h.lip h.obs k t).value (a,j,x) u) ∂seedLaw) =
      bounded f L a k v j t x := by
  induction t generalizing j x with
  | zero =>
    change (∫ _ : ℝ, v x ∂seedLaw) = _
    cases j <;> simp [bounded]
  | succ t ih =>
    refine ((S.stageExec h.lip h.obs k).link_mean
      ((S.loopExec h.lip h.obs k t).pre renew_m) le_rfl (a,j,x) hv).trans ?_
    let r := (S.stageExec h.lip h.obs k).value (a,j,x)
    let w := fun s : State d => bounded f L a k v s.1 t s.2
    have hw : BM w :=
      ⟨measurable_from_prod_countable_right (fun i => (h.bounded_bm hv i t).meas),1,
        fun s => h.bounded_bound hv hb s.1 t s.2⟩
    refine Eq.trans (b := ∫ u, w (r u) ∂seedLaw) ?_ ?_
    · exact integral_congr_ae (Eventually.of_forall fun u => ih (r u).1 (r u).2)
    · unfold r
      cases j with
      | zero =>
        simp_rw [S.stage_zero]
        simp [w,bounded]
      | succ j =>
        rw [bounded]
        exact S.stage_mean h.lip h.obs k a j x hw

end Source

end GaussianTilts.Joint
