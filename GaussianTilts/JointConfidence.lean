module

public import GaussianTilts.JointPilotRun
public import GaussianTilts.JointAccuracy

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {p : Randomized d Unit ℝ} {A ε l L : ℝ}

/-- Integrate a conditional error guarantee while allowing one unit
of error on an exceptional set of pilot outcomes. -/
theorem confidence {F : ℝ × ℝ → ℝ} (hm : BM F) (hb : ∀ z, |F z| ≤ 1)
    {s : Set ℝ} (hs : MeasurableSet s) (hp : seedLaw.real s ≤ ε/4)
    (he : 0 ≤ ε) (hg : ∀ x ∉ s, |∫ y, F (x,y) ∂seedLaw| ≤ ε/2) :
    |∫ x, ∫ y, F (x,y) ∂seedLaw ∂seedLaw| ≤ 3*ε/4 := by
  have hi := (hm.int pairSeed).integral_prod_left
  have ht : Integrable (s.indicator (1 : ℝ → ℝ)) seedLaw :=
    (integrable_const _).indicator hs
  refine abs_integral_le_integral_abs.trans (le_trans
    (integral_mono hi.abs (ht.add (integrable_const (ε/2))) ?_) ?_)
  · intro x
    rw [Pi.add_apply]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx,Pi.one_apply]
      have hv : BM (fun y => F (x,y)) := hm.comp (measurable_const.prodMk measurable_id)
      exact (abs_int_le hv (fun y => hb (x,y))).trans (le_add_of_nonneg_right (by positivity))
    · rw [Set.indicator_of_notMem hx,zero_add]
      exact hg x hx
  · simp only [Pi.add_apply]
    rw [integral_add ht (integrable_const _),integral_indicator_one hs,integral_const,
      probReal_univ,one_smul]
    linarith

namespace Source
variable (S : Source d l) (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f)

def algorithm (p : Randomized d Unit ℝ) (L ε : ℝ) : Randomized d Unit (Space d) :=
  link p (adapt (S.sample L (length L) (visits ε+1) (rounds ε)) Prod.snd measurable_snd)

def run (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f) (U : Execution p f 1 A) (ε : ℝ) :
    Execution (S.algorithm p L ε) f 1 (A+S.loopCost (length L) (rounds ε)) :=
  U.link ((S.sampleExec hL hf (length L) (visits ε+1) (rounds ε)).pre measurable_snd) le_rfl

theorem run_moment {U : Execution p f 1 A} (hu : Moment U l (l*A)) (ε : ℝ) :
    Moment (S.run hL hf U ε) l (l*A + (rounds ε:ℝ)*((length L:ℝ)+l)) :=
  hu.link ((S.sample_moment hL hf _ _ _).pre measurable_snd)

theorem run_error {U : Execution p f 1 A}
    (hu : seedLaw.real {t | 1 < |logZ f - U.value () t|} ≤ ε/4)
    (he : 0 < ε) (hε : ε ≤ 1/2) {v : Space d → ℝ} (hv : BM v) (hb : ∀ x, |v x| ≤ 1)
    (hc : (∫ x, v x ∂target f) = 0) :
    |∫ t, v ((S.run hL hf U ε).value () t) ∂seedLaw| ≤ 3*ε/4 := by
  let V := S.sampleExec hL hf (length L) (visits ε+1) (rounds ε)
  let F (z : ℝ × ℝ) := v (V.value (U.value () z.1) z.2)
  have hm : BM F :=
    hv.comp (V.out_m.comp (((U.value_m _).comp measurable_fst).prodMk measurable_snd))
  have hs := measurableSet_lt (measurable_const (a := (1:ℝ)))
    ((measurable_const (a := logZ f)).sub (U.value_m ())).abs
  refine le_trans (le_of_eq (congrArg abs
    (U.link_mean (V.pre (X := ℝ) (W := Unit × ℝ) measurable_snd) le_rfl () hv))) ?_
  refine confidence hm (fun z => hb _) hs hu he.le (fun x hx => ?_)
  have h : Good f L (U.value () x) (length L) := ⟨hL,hf,le_of_not_gt hx,Nat.le_ceil _⟩
  refine (S.sample_error h hv hb hc (visits ε) (rounds ε)).trans ?_
  linarith [ideal_bound he hε,stopping_bound he hε]

end Source

end GaussianTilts.Joint
