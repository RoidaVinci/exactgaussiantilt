module
public import GaussianTilts.BalancedRoute

@[expose] public section

/-! Exact component expansion of the stopped score. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical Finset

variable (f : E d → ℝ) (x : Scene d)

/-- Score and fee after the first n potential levels. -/
def partialValue (n : ℕ) :=
  ∑ i ∈ range n, if reach f x i then value f x i else 0

def partialFee (n : ℕ) :=
  ∑ i ∈ range n, if reach f x i then size fast i else 0

def remaining (n k : ℕ) :=
  if reach f x n then
    score fast f (track x) x.2.2.2 k n (plane x n).1 (plane x n).2
  else 0

theorem remaining_succ (n k : ℕ) :
    remaining f x n (k+1) = (if reach f x n then value f x n else 0) +
      remaining f x (n+1) k := by
  rw [remaining,remaining,reach_step]
  by_cases h : reach f x n
  · rw [ite_eq_left h,ite_eq_left h,score]
    simp only [h,true_and,trigger,testStat,value,entries,current,plane,path]
    rfl
  · simp [h]

theorem partial_add (n k : ℕ) :
    partialValue f x n + remaining f x n k =
      score fast f (track x) x.2.2.2 (k+n) 0 x.2.2.1 0 := by
  induction n generalizing k with
  | zero =>
    simp only [partialValue,range_zero,sum_empty,remaining,ite_eq_left (reach_zero f x),
      plane,path,zero_add,Nat.add_zero]
  | succ n ih =>
    have he : partialValue f x (n+1) = partialValue f x n +
        (if reach f x n then value f x n else 0) := sum_range_succ _ _
    rw [he,add_assoc,← remaining_succ,ih,show k+1+n = k+(n+1) by omega]

theorem partial_full : partialValue f x (length x) = output f x := by
  have h := partial_add f x (length x) 0
  simp only [remaining,score,ite_self,add_zero,zero_add] at h
  exact h

def piece (i : ℕ) (b : Bool) :=
  if reach f x i then amplitude i b * weightAt f x i b else 0

theorem piece_nonneg (i : ℕ) (b : Bool) : 0 ≤ piece f x i b := by
  unfold piece
  split
  · exact mul_nonneg (amplitude_pos i b).le (weightAt_pos _ _ _ _).le
  · exact le_rfl

theorem output_minus : output f x - 4.65 =
    ∑ i ∈ range (length x), (piece f x i false + piece f x i true) := by
  have h (i : ℕ) : (if reach f x i then value f x i else 0) =
      (if i = 0 then 4.65 else 0) + (piece f x i false + piece f x i true) := by
    by_cases hr : reach f x i
    · simp only [hr,ite_true,value_split,piece]
    · have hz : i ≠ 0 := by rintro rfl; exact hr (reach_zero f x)
      simp [piece,hr,hz]
  rw [← partial_full,partialValue]
  simp_rw [h]
  rw [sum_add_distrib]
  have hpos : 0 < length x := by rw [length]; omega
  simp [hpos]

theorem total_pieces :
    ENNReal.ofReal (output f x - 4.65) =
      ∑' i, (ENNReal.ofReal (piece f x i false) + ENNReal.ofReal (piece f x i true)) := by
  rw [output_minus,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    add_nonneg (piece_nonneg _ _ _ _) (piece_nonneg _ _ _ _))]
  rw [tsum_eq_sum (s := range (length x))]
  · refine sum_congr rfl (fun i _ => ?_)
    exact ENNReal.ofReal_add (piece_nonneg _ _ _ _) (piece_nonneg _ _ _ _)
  · intro i hi
    have h : ¬reach f x i := fun hr => hi (mem_range.mpr (reach_finite _ _ i hr))
    simp [piece,h]

end GaussianTilts.Paper.Balanced.Wrapper
