module

public import GaussianTilts.JointSource

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {l L : ℝ}

namespace Source
variable (S : Source d l) (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f)

def moves (L : ℝ) : ℕ → Randomized d (Position d) (Space d)
  | 0 => Program.pure _ (fun z => z.1.2) measurable_fst.snd
  | k+1 => link (transitionProgram S.policy L) (adapt (moves L k) offsetPair offsetPair_m)

def moveCost (k : ℕ) := (k:ℝ) * unitCost S.constant

def stepExec := transitionExecution hL hf le_rfl S.nonneg S.exactOn

def movesExec (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f) (k : ℕ) : Execution (S.moves L k) f 1 (S.moveCost k) :=
  Nat.rec (motive := fun k => Execution (S.moves L k) f 1 (S.moveCost k))
    ((Execution.pure f le_rfl (Y := Space d) (X := Position d) measurable_fst.snd).relax
      (by simp [moveCost]))
    (fun k U => ((S.stepExec hL hf).link (U.pre offsetPair_m) le_rfl).relax (D := S.moveCost (k+1))
      (by rw [moveCost,moveCost,Nat.cast_succ,add_mul,one_mul,add_comm])) k

theorem moves_mean (k : ℕ) (a : ℝ) (x : Space d) {v : Space d → ℝ} (hv : BM v) :
    (∫ t, v ((S.movesExec hL hf k).value (a,x) t) ∂seedLaw) = walk f L a v k x := by
  induction k generalizing x with
  | zero =>
    change (∫ _ : ℝ, v x ∂seedLaw) = v x
    simp
  | succ k ih =>
    refine ((S.stepExec hL hf).link_mean
      ((S.movesExec hL hf k).pre offsetPair_m) le_rfl (a,x) hv).trans ?_
    change (∫ s, ∫ t, v ((S.movesExec hL hf k).value
      (a,(S.stepExec hL hf).value (a,x) s) t) ∂seedLaw ∂seedLaw) = _
    simp_rw [ih]
    rw [walk_succ]
    exact transition_mean hL hf le_rfl S.nonneg S.exactOn a x (hv.walk hL hf a k)

theorem moves_moment (k : ℕ) : Moment (S.movesExec hL hf k) l k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero]
    exact (Moment.pure f l (Y := Space d) (X := Position d) measurable_fst.snd).relax
      (D := S.moveCost 0) (by simp [moveCost])
  | succ k ih =>
    have h := (S.transition_moment hL hf).link (ih.pre offsetPair_m)
    exact (h.relax (D := S.moveCost (k+1))
      (by rw [moveCost,moveCost,Nat.cast_succ,add_mul,one_mul,add_comm])).mono
        (by rw [Nat.cast_succ,add_comm])

end Source

end GaussianTilts.Joint
