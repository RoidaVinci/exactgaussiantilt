module

public import GaussianTilts.LatencyCoinCounts

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

/-! A terminal path with b+1 ones supplies a fixed amount of probability
mass. We compare it to the requested coefficients uniformly in b. -/

variable {n : ℕ} {A : ℝ}

def capacity (n m : ℕ) := ∑ u ∈ Finset.range n, words n u m
def request (n : ℕ) (A : ℝ) (m : ℕ) := ∑ i ∈ Finset.range (m+1), A * term n m i
def rate (n : ℕ) (A : ℝ) (m : ℕ) := request n A m / capacity n m

@[simp] theorem term_zero (n m : ℕ) : term n m 0 = words n n m := by simp [term]
theorem term_nonneg (hn : 0 < n) (m i : ℕ) : 0 ≤ term n m i := words_nonneg hn _ _

theorem base_positive (hn : 0 < n) (m : ℕ) : 0 < words n n m := by
  have he := term_formula hn (show 0 ≤ m by omega)
  simp only [term_zero, Nat.cast_zero, zero_add, one_mul, Nat.sub_zero] at he
  have hm : m ≤ n*(m+1) := by nlinarith
  have hp : 0 < ((n*(m+1)).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  exact pos_of_mul_pos_right (he.trans_gt hp) (by positivity)

theorem suffix_le (hn : 16 ≤ n) (m u : ℕ) (hu : u ≤ n) (hw : n ≤ u+n/8) :
    words n n m ≤ 2 * words n u m := by
  cases m with
  | zero => norm_num
  | succ m =>
    have hn' : 0 < n := by omega
    have hs : ((n:ℝ)-1) * words n (2*n) m ≤ 2 * words n n (m+1) := by
      simpa [term,mul_comm n 2] using term_decay hn' (show 0 < m+1 by omega)
    have ht : words n n (m+1) - words n u (m+1) ≤ (↑(n-u):ℝ) * words n (2*n) m := by
      have h := Finset.sum_range_sub (fun j => words n (u+j) (m+1)) (n-u)
      simp only [Nat.add_sub_of_le hu,Nat.add_zero,← Nat.add_assoc] at h
      rw [← h]
      have he : (↑(n-u):ℝ) * words n (2*n) m =
          ∑ _i ∈ Finset.range (n-u), words n (2*n) m := by simp
      rw [he]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [words_step hn',add_sub_cancel_left]
      exact words_mono hn' m (show u+j+n ≤ 2*n by have := Finset.mem_range.mp hj; omega)
    have h₁ : 4 * (↑(n-u):ℝ) ≤ (n:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 4 * (n-u) + 1 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right h₁ (words_nonneg hn' (2*n) m)]

theorem capacity_bound (hn : 16 ≤ n) (m : ℕ) :
    (n:ℝ) * words n n m ≤ 32 * capacity n m := by
  have hn' : 0 < n := by omega
  let b := n/8
  let u := n-b
  have h : (b:ℝ) * words n n m ≤ 2 * capacity n m := by
    have hcut : u+b = n := by unfold u b; omega
    have hs : Finset.range n = Finset.range (u+b) := by rw [hcut]
    rw [capacity,hs,Finset.sum_range_add]
    have hm := Finset.sum_nonneg (s := Finset.range u) fun i _ => words_nonneg hn' i m
    refine le_trans (b := 2 * ∑ j ∈ Finset.range b, words n (u+j) m) ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) zero_le_two)
    have he : (b:ℝ) * words n n m = ∑ _j ∈ Finset.range b, words n n m := by simp
    rw [he,Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact suffix_le hn m (u+j) (by omega) (by unfold b at *; omega)
  have hw : (n:ℝ) ≤ 16 * b := by
    exact_mod_cast (show n ≤ 16 * b by unfold b; omega)
  linarith [mul_le_mul_of_nonneg_right hw (words_nonneg hn' n m)]

theorem capacity_positive (hn : 16 ≤ n) (m : ℕ) : 0 < capacity n m := by
  have hn' : 0 < n := by omega
  have h : 0 < (n:ℝ) * words n n m := mul_pos (by positivity) (base_positive hn' m)
  linarith [capacity_bound hn m]

theorem request_bound (hn : 16 ≤ n) (hA : 0 ≤ A) (ha : 64*A ≤ n) (m : ℕ) :
    request n A m ≤ capacity n m := by
  have hn' : 0 < n := by omega
  have haux (l : ℕ) (hl : l ≤ m) :
      (∑ i ∈ Finset.range (l+1), term n m i) + term n m l ≤ 2 * term n m 0 := by
    induction l with
    | zero => simp [two_mul]
    | succ l ih =>
      have hn'' : (16:ℝ) ≤ n := by exact_mod_cast hn
      have hl' : l < m := hl
      have he := term_decay hn' hl'
      rw [Finset.sum_range_succ]
      linarith [ih hl'.le,term_nonneg hn' m (l+1), mul_le_mul_of_nonneg_right hn'' (term_nonneg hn' m (l+1))]
  have hm : (∑ i ∈ Finset.range (m+1), term n m i) ≤ 2 * words n n m := by
    rw [← term_zero]
    exact (le_add_of_nonneg_right (term_nonneg hn' m m)).trans (haux m le_rfl)
  rw [request,← Finset.mul_sum]
  linarith [capacity_bound hn m, mul_le_mul_of_nonneg_left hm hA,
    mul_le_mul_of_nonneg_right ha (words_nonneg hn' n m)]

theorem rate_range (hn : 16 ≤ n) (hA : 0 ≤ A) (ha : 64*A ≤ n) (m : ℕ) :
    rate n A m ∈ Icc 0 1 := by
  have hp := capacity_positive hn m
  refine ⟨div_nonneg ?_ hp.le,(div_le_one hp).mpr (request_bound hn hA ha m)⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg hA (term_nonneg (by omega) m i)

theorem rate_capacity (hn : 16 ≤ n) (A : ℝ) (m : ℕ) :
    rate n A m * capacity n m = request n A m :=
  div_mul_cancel₀ _ (capacity_positive hn m).ne'

end GaussianTilts.Latency.Coin
