module

public import GaussianTilts.Additional
public import GaussianTilts.BalancedEnvelope

@[expose] public section

/-! Thresholds and the probe-independent part of the two level schedules.
All numerical inequalities below are proved by ordered-field arithmetic. -/

open Real Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Scheme

theorem ratio_pos : 0 < ratio := by
  unfold ratio
  positivity

theorem ratio_fifth : ratio^5 = 1/2 := by
  rw [ratio, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem ratio_lower : 0.87055 < ratio := by
  by_contra! h
  have hu := pow_le_pow_left₀ ratio_pos.le h 5
  rw [ratio_fifth] at hu
  norm_num at hu

theorem ratio_upper : ratio < 0.87056 := by
  by_contra! h
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.87056) h 5
  rw [ratio_fifth] at hu
  norm_num at hu

theorem ratio_lt : ratio < 1 := ratio_upper.trans (by norm_num)

variable (s : Scheme)

theorem entry_bounds (i : ℕ) (hi : i ≤ 12) :
    1 ≤ s.entries[i]?.getD 0 ∧ s.entries[i]?.getD 0 ≤ 45 := by
  cases s <;> interval_cases i <;> decide

theorem gap_bounds (j : ℕ) : 0 < s.gap j ∧ s.gap j ≤ 45/1000 := by
  have h := s.entry_bounds (min j 12) (min_le_right _ _)
  have hlo : (0:ℝ) < (s.entries[min j 12]?.getD 0 : ℕ) := by exact_mod_cast h.1
  have hhi : ((s.entries[min j 12]?.getD 0 : ℕ) : ℝ) ≤ 45 := by exact_mod_cast h.2
  rw [gap]
  exact ⟨mul_pos (div_pos hlo (by norm_num)) (pow_pos ratio_pos _),
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ratio_pos.le ratio_lt.le)).trans
      (div_le_div_of_nonneg_right hhi (by norm_num))⟩

theorem threshold_step (j : ℕ) : s.threshold (j+1) = s.threshold j + s.gap j := by
  rw [threshold,threshold,sum_range_succ,add_assoc]

theorem threshold_strict : StrictMono s.threshold := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [threshold_step]
  exact lt_add_of_pos_right _ (s.gap_bounds j).1

theorem start_le (j : ℕ) : s.start ≤ s.threshold j := by
  simpa [threshold] using s.threshold_strict.monotone (Nat.zero_le j)

theorem start_pos : 0 < s.start := by cases s <;> norm_num [start]

theorem threshold_pos (j : ℕ) : 0 < s.threshold j := s.start_pos.trans_le (s.start_le j)

theorem gap_lt (j : ℕ) : s.gap j < s.threshold j := by
  apply ((s.gap_bounds j).2.trans_lt _).trans_le (s.start_le j)
  cases s <;> norm_num [start]

theorem gap_tail (j : ℕ) (hj : 12 ≤ j) : s.gap (j+1) = s.gap j * ratio := by
  rw [gap,gap,min_eq_right hj,min_eq_right (by omega : 12 ≤ j+1),
    show j+1-12 = j-12+1 by omega,pow_succ,mul_assoc]

theorem threshold_add (n : ℕ) :
    s.threshold (n+12) = s.threshold 12 + s.gap 12 * ∑ i ∈ range n, ratio^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : s.gap (n+12) = s.gap 12 * ratio^n := by
      simp [gap]
    rw [show n.succ + 12 = n+12+1 by omega,threshold_step,ih,h,sum_range_succ,
      mul_add,add_assoc]

def limit := s.threshold 12 + s.gap 12 * (1-ratio)⁻¹

theorem limit_lt : s.limit < s.shift := by
  have h : (1-ratio)⁻¹ ≤ (1-(0.87056:ℝ))⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [ratio_upper])
  apply lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_left h (s.gap_bounds 12).1.le) _)
  cases s <;> norm_num [threshold,start,gap,entries,shift,sum_range_succ]

theorem threshold_limit : Tendsto s.threshold atTop (𝓝 s.limit) := by
  rw [← tendsto_add_atTop_iff_nat 12]
  rw [show (fun n => s.threshold (n+12)) =
    fun n => s.threshold 12 + s.gap 12 * ∑ i ∈ range n, ratio^i from funext s.threshold_add]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    (hasSum_geometric_of_lt_one ratio_pos.le ratio_lt).tendsto_sum_nat)

theorem threshold_lt (j : ℕ) : s.threshold j < s.shift := by
  apply lt_of_le_of_lt _ s.limit_lt
  exact ge_of_tendsto s.threshold_limit ((eventually_ge_atTop j).mono fun _ hj =>
    s.threshold_strict.monotone hj)

end GaussianTilts.Paper.Balanced.Scheme
