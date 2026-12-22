module

public import GaussianTilts.JointVariance

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {L a : ℝ} {f u v : Space d → ℝ} {k : ℕ}

def ideal (f : Space d → ℝ) (L a : ℝ) (k : ℕ) (v : Space d → ℝ) : ℕ → Space d → ℝ
  | 0 => v
  | j+1 => visit f L a k (ideal f L a k v j)

def bounded (f : Space d → ℝ) (L a : ℝ) (k : ℕ) (v : Space d → ℝ) :
    ℕ → ℕ → Space d → ℝ
  | 0, _ => v
  | _+1, 0 => v
  | j+1, t+1 => transition f L a k (∫ x, bounded f L a k v (j+1) t x ∂gaussian d)
      (bounded f L a k v j t)

namespace Good

theorem ideal_bm (h : Good f L a k) (hv : BM v) (j : ℕ) : BM (ideal f L a k v j) := by
  induction j with
  | zero => exact hv
  | succ j ih => rw [ideal]; exact h.visit_bm ih

theorem ideal_bound (h : Good f L a k) (hv : BM v) (hb : ∀ x, |v x| ≤ 1) (j : ℕ) :
    ∀ x, |ideal f L a k v j x| ≤ 1 := by
  induction j with
  | zero => exact hb
  | succ j ih => rw [ideal]; exact h.visit_bound (h.ideal_bm hv j) ih

theorem ideal_centered (h : Good f L a k) (hv : BM v) (he : (∫ x, v x ∂target f) = 0)
    (j : ℕ) : (∫ x, ideal f L a k v j x ∂target f) = 0 := by
  induction j with
  | zero => exact he
  | succ j ih => rw [ideal,h.visit_target (h.ideal_bm hv j),ih]

theorem ideal_variance (h : Good f L a k) (hv : BM v) (hb : ∀ x, |v x| ≤ 1)
    (he : (∫ x, v x ∂target f) = 0) (j : ℕ) :
    second (target f) (ideal f L a k v j) ≤ (1/4)^j := by
  have := h.obs.probability
  induction j with
  | zero =>
    rw [ideal,pow_zero,second]
    refine (integral_mono (hv.sq.int _) (integrable_const 1) (fun x => ?_)).trans_eq (by simp)
    exact (sq_le_one_iff_abs_le_one _).mpr (hb _)
  | succ j ih =>
    rw [ideal,pow_succ']
    exact (h.relax (h.ideal_bm hv j) (h.ideal_centered hv he j)).1.trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem ideal_accuracy (h : Good f L a k) (hv : BM v) (hb : ∀ x, |v x| ≤ 1)
    (he : (∫ x, v x ∂target f) = 0) (j : ℕ) :
    |∫ x, ideal f L a k v (j+1) x ∂gaussian d| ≤ 2*(1/2)^j := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : (0:ℝ) ≤ 2*(1/2)^j)).mp
  rw [sq_abs,ideal,h.visit_gaussian (h.ideal_bm hv j),mul_pow,← pow_mul,
    mul_comm j, pow_mul,show ((1:ℝ)/2)^2=1/4 by norm_num,show (2:ℝ)^2=4 by norm_num]
  exact (h.relax (h.ideal_bm hv j) (h.ideal_centered hv he j)).2.trans
    (mul_le_mul_of_nonneg_left (h.ideal_variance hv hb he j) (by norm_num))

theorem bounded_bm (h : Good f L a k) (hv : BM v) (j t : ℕ) :
    BM (bounded f L a k v j t) := by
  induction t generalizing j with
  | zero => cases j <;> rw [bounded] <;> exact hv
  | succ t ih =>
    cases j with
    | zero => rw [bounded]; exact hv
    | succ j => rw [bounded]; exact h.transition_bm _ (ih j)

theorem bounded_bound (h : Good f L a k) (hv : BM v) (hb : ∀ x, |v x| ≤ 1) (j t : ℕ) :
    ∀ x, |bounded f L a k v j t x| ≤ 1 := by
  induction t generalizing j with
  | zero => cases j <;> rw [bounded] <;> exact hb
  | succ t ih =>
    cases j with
    | zero => rw [bounded]; exact hb
    | succ j =>
      rw [bounded]
      apply h.walk_bound (combine_bm h.obs.1 _ _ (h.bounded_bm hv j t))
      intro x
      have hl : 0 ≤ label f a x := (fraction_pos _).le
      have hr : 0 ≤ 1-label f a x := sub_nonneg.mpr (fraction_lt_one _).le
      have hm := abs_int_le (μ := gaussian d) (h.bounded_bm hv (j+1) t) (ih (j+1))
      rw [combine_alt]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg hr]
      linarith [mul_le_of_le_one_right hl (ih j x),mul_le_of_le_one_right hr hm]

end Good

end GaussianTilts.Joint
