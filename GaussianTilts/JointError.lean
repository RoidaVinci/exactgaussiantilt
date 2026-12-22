module

public import GaussianTilts.JointIdeal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {L a : ℝ} {f u v : Space d → ℝ} {k : ℕ}

namespace Good

theorem difference (h : Good f L a k) (hu : BM u) (hv : BM v)
    {c r D : ℝ} (hd : |c-r| ≤ D) (he : ∀ x, |u x-v x| ≤ D/2) (x : Space d) :
    |transition f L a k c u x - transition f L a k r v x| ≤
      D - (D/2)*walk f L a (label f a) k x := by
  let z := fun y => combine f a c u y - combine f a r v y
  let w := fun y => D - D/2 * label f a y
  have hz : BM z := (combine_bm h.obs.1 _ _ hu).sub (combine_bm h.obs.1 _ _ hv)
  have hw : BM w := (bm_const D).sub ((bm_const _).mul (label_bm h.obs.1 _))
  have hb : ∀ y, |z y| ≤ w y := by
    intro y
    have hl : 0 ≤ label f a y := (fraction_pos _).le
    have hr : 0 ≤ 1-label f a y := sub_nonneg.mpr (fraction_lt_one _).le
    have eq : z y = label f a y * (u y-v y) + (1-label f a y)*(c-r) := by
      unfold z
      rw [combine_alt,combine_alt]
      ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg hr]
    unfold w
    linarith [mul_le_mul_of_nonneg_left (he y) hl,mul_le_mul_of_nonneg_left hd hr]
  have hw' : walk f L a w k = (fun y => D - D/2*walk f L a (label f a) k y) := by
    unfold w
    rw [walk_const_sub h.lip h.obs _ D ((bm_const _).mul (label_bm h.obs.1 _)),walk_mul]
  have hz' : walk f L a z k =
      (fun y => transition f L a k c u y - transition f L a k r v y) :=
    walk_sub h.lip h.obs _ (combine_bm h.obs.1 _ _ hu) (combine_bm h.obs.1 _ _ hv) k
  have h₁ := walk_mono h.lip h.obs a hz hw (fun y => (abs_le.mp (hb y)).2) k x
  have h₂ := walk_mono h.lip h.obs a ((bm_const 0).sub hw) hz
    (fun y => by simpa only [zero_sub] using (abs_le.mp (hb y)).1) k x
  rw [walk_const_sub h.lip h.obs _ _ hw] at h₂
  rw [hw',hz'] at h₁ h₂
  simp only [zero_sub] at h₂
  exact abs_le.mpr ⟨h₂,h₁⟩

theorem error_step (h : Good f L a k) (hu : BM u) (hv : BM v)
    {c r D : ℝ} (hd : |c-r| ≤ D) (he : ∀ x, |u x-v x| ≤ D/2) :
    (∀ x, |transition f L a k c u x - transition f L a k r v x| ≤ 2*(D*(15/16))) ∧
    |(∫ x, transition f L a k c u x ∂gaussian d) -
      ∫ x, transition f L a k r v x ∂gaussian d| ≤ D*(15/16) := by
  have hb := h.difference hu hv hd he
  have hp := (abs_nonneg _).trans hd
  have hl := label_bm h.obs.1 a
  constructor
  · intro x
    have hx := walk_mono h.lip h.obs a (bm_const 0) hl (fun _ => (fraction_pos _).le) k x
    rw [h.walk_const] at hx
    linarith [hb x,mul_nonneg hp hx]
  · rw [← integral_sub ((h.transition_bm c hu).int _) ((h.transition_bm r hv).int _)]
    refine abs_integral_le_integral_abs.trans ?_
    have ht := (bm_const (D/2)).mul (hl.walk h.lip h.obs a k)
    have hi := (h.transition_bm c hu).sub (h.transition_bm r hv)
    refine (integral_mono (hi.int _).abs (((bm_const D).sub ht).int _) hb).trans ?_
    rw [integral_sub (integrable_const _) (ht.int _),integral_const_mul,integral_const,
      probReal_univ,one_smul]
    have hf : 1/8 ≤ ∫ x, walk f L a (label f a) k x ∂gaussian d := h.prob_lower
    linarith [mul_le_mul_of_nonneg_left hf hp]

end Good

def err (j t : ℕ) : ℝ := 2*4^j*(15/16)^t

theorem err_pos (j t : ℕ) : 0 < err j t := by unfold err; positivity

namespace Good

theorem bounded_error (h : Good f L a k) (hv : BM v) (hb : ∀ x, |v x| ≤ 1) (j t : ℕ) :
    (∀ x, |ideal f L a k v j x - bounded f L a k v j t x| ≤ 2*err j t) ∧
    |(∫ x, ideal f L a k v j x ∂gaussian d) -
      ∫ x, bounded f L a k v j t x ∂gaussian d| ≤ err j t := by
  induction t generalizing j with
  | zero =>
    have h₁ : 2 ≤ err j 0 := by
      simp only [err,pow_zero,mul_one]
      linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 4)]
    constructor
    · intro x
      exact (abs_sub _ _).trans (by linarith [h.ideal_bound hv hb j x,h.bounded_bound hv hb j 0 x])
    · refine (abs_sub _ _).trans ?_
      linarith [abs_int_le (μ := gaussian d) (h.ideal_bm hv j) (h.ideal_bound hv hb j),
        abs_int_le (μ := gaussian d) (h.bounded_bm hv j 0) (h.bounded_bound hv hb j 0)]
  | succ t ih =>
    cases j with
    | zero => simp [ideal,bounded,(err_pos 0 (t+1)).le]
    | succ j =>
      have hs := (ih (j+1)).2
      rw [ideal,h.visit_gaussian (h.ideal_bm hv j)] at hs
      have hp : ∀ x, |ideal f L a k v j x - bounded f L a k v j t x| ≤ err (j+1) t/2 := by
        rw [show err (j+1) t/2 = 2*err j t by unfold err; rw [pow_succ]; ring]
        exact (ih j).1
      rw [ideal,bounded,show err (j+1) (t+1) = err (j+1) t*(15/16) by
        unfold err; rw [pow_succ (15/16:ℝ)]; ring]
      exact h.error_step (h.ideal_bm hv j) (h.bounded_bm hv j t) hs hp

end Good

end GaussianTilts.Joint
