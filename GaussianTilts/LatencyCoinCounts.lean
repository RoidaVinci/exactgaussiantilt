module

public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

/-! The queue has u jobs. Each flip removes one job, a one adds n new
jobs, and we stop when no job remains. The count of terminal words with
m ones has an elementary two-variable recursion. -/

variable {n : ℕ}

def words (n u : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => ((u+n*(m+1)).choose (m+1) : ℝ) -
      n * ((u+n*(m+1)-1).choose m : ℝ)

@[simp] theorem words_zero (n u : ℕ) : words n u 0 = 1 := rfl

theorem words_formula (hn : 0 < n) (u m : ℕ) :
    (u+n*m:ℝ) * words n u m = u * ((u+n*m).choose m : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    have hpos : 0 < u+n*(m+1) := by positivity
    have h := Nat.add_one_mul_choose_eq (u+n*(m+1)-1) m
    rw [Nat.sub_add_cancel hpos] at h
    have he : ((u:ℝ)+n*(m+1)) * ((u+n*(m+1)-1).choose m : ℝ) =
        ((u+n*(m+1)).choose (m+1) : ℝ) * (m+1) := by exact_mod_cast h
    rw [words]
    push_cast
    linear_combination -(n:ℝ) * he

theorem words_nonneg (hn : 0 < n) (u m : ℕ) : 0 ≤ words n u m := by
  cases m with
  | zero => simp
  | succ m =>
    have h : 0 < (u:ℝ) + n * (↑(m+1:ℕ):ℝ) := by positivity
    exact nonneg_of_mul_nonneg_right ((words_formula hn u (m+1)).symm ▸
      (show 0 ≤ (u:ℝ) * ((u+n*(m+1)).choose (m+1) : ℝ) by positivity)) h

theorem empty_succ (hn : 0 < n) (m : ℕ) : words n 0 (m+1) = 0 := by
  have h := words_formula hn 0 (m+1)
  simp only [Nat.cast_zero,zero_add,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem words_step (hn : 0 < n) (u m : ℕ) :
    words n (u+1) (m+1) = words n u (m+1) + words n (u+n) m := by
  have h : 0 < u+n*(m+1) := by positivity
  have h₁ := Nat.choose_succ_succ' (u+n*(m+1)) m
  rw [words,words,show u+1+n*(m+1) = u+n*(m+1)+1 by omega,h₁,
    Nat.add_sub_cancel,Nat.cast_add]
  cases m with
  | zero =>
    simp only [words_zero,Nat.choose_zero_right,Nat.cast_one]
    ring
  | succ m =>
    have h₂ := Nat.choose_succ_succ' (u+n*(m+1+1)-1) m
    rw [Nat.sub_add_cancel h] at h₂
    rw [words,show u+n+n*(m+1) = u+n*(m+1+1) by ring,h₂,Nat.cast_add]
    ring

theorem words_mono (hn : 0 < n) (m : ℕ) : Monotone (fun u => words n u m) := by
  apply monotone_nat_of_le_succ
  intro u
  cases m with
  | zero => exact le_rfl
  | succ m =>
    exact (le_add_of_nonneg_right (words_nonneg hn (u+n) m)).trans_eq (words_step hn u m).symm

/-- This diagonal coefficient pays for the (i+1)st power of the odds. -/
def term (n m i : ℕ) := words n (n*(i+1)) (m-i)

theorem term_formula (hn : 0 < n) {i m : ℕ} (hi : i ≤ m) :
    ((m:ℝ)+1) * term n m i = (i+1:ℝ) * ((n*(m+1)).choose (m-i) : ℝ) := by
  have h := words_formula hn (n*(i+1)) (m-i)
  rw [← Nat.mul_add, show i+1+(m-i) = m+1 by omega] at h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] at h
  unfold term
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  linear_combination h

theorem choose_ratio (hn : 1 ≤ n) {m t : ℕ} (ht : t < m) :
    ((n:ℝ)-1) * ((n*(m+1)).choose t : ℝ) ≤ ((n*(m+1)).choose (t+1) : ℝ) := by
  let N := n*(m+1)
  have hs : t+1 ≤ N := by
    dsimp [N]
    nlinarith
  have h : ((n:ℝ)-1) * (t+1) ≤ (↑(N-t):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    dsimp [N]
    push_cast
    have ht' : (t:ℝ) ≤ m := by exact_mod_cast ht.le
    nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+1 by positivity)
  have he : ((N.choose (t+1)):ℝ) * (t+1) = (N.choose t : ℝ) * ↑(N-t) := by
    exact_mod_cast Nat.choose_succ_right_eq N t
  rw [he]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left h (show 0 ≤ (N.choose t:ℝ) by positivity)

theorem term_decay (hn : 1 ≤ n) {m i : ℕ} (hi : i < m) :
    ((n:ℝ)-1) * term n m (i+1) ≤ 2 * term n m i := by
  have hs := choose_ratio hn (show m-(i+1) < m by omega)
  rw [show m-(i+1)+1 = m-i by omega] at hs
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
  rw [mul_left_comm, term_formula hn hi, mul_left_comm _ 2, term_formula hn hi.le]
  push_cast
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans <| by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α:=ℝ) i)]) (by positivity)

end GaussianTilts.Latency.Coin
