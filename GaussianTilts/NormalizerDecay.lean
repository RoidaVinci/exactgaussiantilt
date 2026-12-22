module

public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Elementary series estimates shared by the normalizer and the path grid. -/

def decay (p : ℕ) (a : ℝ) (k : ℕ) := ((k:ℝ)+1)^p * Real.exp (-a*k)

theorem decay_pos (p : ℕ) (a : ℝ) (k : ℕ) : 0 < decay p a k := by
  unfold decay
  positivity

theorem decay_summable (p : ℕ) {a : ℝ} (ha : 0 < a) : Summable (decay p a) := by
  have h := ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul p ha)).mul_right (Real.exp a)
  refine h.congr fun k => ?_
  rw [mul_assoc,← Real.exp_add]
  push_cast
  rw [show -a*((k:ℝ)+1)+a = -a*k by ring]
  rfl

theorem decay_tsum_pos (p : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < ∑' k, decay p a k :=
  (decay_pos p a 0).trans_le
    ((decay_summable p ha).le_tsum 0 (fun k _ => (decay_pos _ _ k).le))

theorem scale_decay {x B s : ℝ} (hs : 0 ≤ s) (hx : x ≤ B-s) :
    scale x ≤ Real.exp (-s/8) * scale B := by
  unfold scale
  rw [mul_left_comm (Real.exp _) _ (Real.exp _),← Real.exp_add]
  have h1 := Real.sqrt_le_sqrt (hx.trans (sub_le_self _ hs))
  have h2 : x/8 ≤ -s/8+B/8 := by linarith
  exact mul_le_mul (by gcongr) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)

theorem scale_one {B : ℝ} (hB : 0 ≤ B) : 1 ≤ scale B :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (Real.one_le_exp (by positivity))

end GaussianTilts.Normalizer
