module

public import GaussianTilts.Additional
public import GaussianTilts.AllocPointwise

@[expose] public section

open Real Finset
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m k p : ℕ} {a b T s x y : ℝ}

theorem filterConstant_pos (a : ℝ) (hp : 0 < p) : 0 < filterConstant a p := by
  unfold filterConstant
  positivity

theorem reward_nn (a T s : ℝ) : 0 ≤ reward a T s := le_max_right _ _

theorem reward_mono (a : ℝ) (hT : 0 < T) (hx : 0 < x) (hxy : x ≤ y) :
    reward a T x ≤ reward a T y :=
  max_le_max (add_le_add_right (log_le_log (div_pos hx hT)
    (div_le_div_of_nonneg_right hxy hT.le)) _) le_rfl

theorem reward_power (a : ℝ) (hp : 0 < p) (hT : 0 < T) (hs : 0 < s) :
    filterConstant a p * reward a T s ^ p ≤ s/T := by
  have he := Allocation.reward_power hp (mul_pos (exp_pos (a-1)) (div_pos hs hT))
  have h : Allocation.reward (exp (a-1) * (s/T)) = reward a T s := by
    unfold Allocation.reward reward
    rw [log_mul (exp_pos _).ne' (div_pos hs hT).ne', log_exp]
    congr 1
    ring
  rw [h] at he
  apply (mul_le_mul_of_nonneg_left he (filterConstant_pos a hp).le).trans
  rw [← mul_assoc, ← mul_assoc]
  have hc : filterConstant a p * Allocation.expFactor p * exp (a-1) = 1 := by
    rw [filterConstant, Allocation.expFactor, mul_mul_mul_comm, ← mul_pow, div_mul_div_cancel₀
      (show (p:ℝ) ≠ 0 by positivity), div_self (exp_pos _).ne', one_pow, mul_one,
      ← exp_add, ← exp_add, show -a + 1 + (a-1) = 0 by ring, exp_zero]
  rw [hc, one_mul]

theorem pair_power (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) : |x-y|^p ≤ x^p + y^p := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hy) _).trans
      (le_add_of_nonneg_right (pow_nonneg hy _))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hx) _).trans
      (le_add_of_nonneg_left (pow_nonneg hx _))

theorem initialPrice_pos (a : ℝ) (hb : 0 < b) : 0 < initialPrice a b := by
  unfold initialPrice
  positivity

theorem initial_envelope : InitialEnvelope := by
  intro m _ a T b S hT hb hS
  let U := initialReward a T S
  have h₁ : cap b U ≤ initialPrice a b * (filterConstant a 1 * U) := by
    apply (min_le_right _ _).trans
    rw [initialPrice,filterConstant]
    norm_num
    rw [show exp (a-1) = exp a / exp 1 by rw [exp_sub], exp_neg]
    apply le_of_eq
    field_simp
  have h₂ : filterConstant a 1 * U ≤ (𝔼 i, S i)/T := by
    rw [show U = 𝔼 i, reward a T (S i) from rfl, mul_expect, expect_div]
    exact expect_le_expect fun i _ => by simpa using reward_power a one_pos hT (hS i)
  exact ⟨h₁,h₂,h₁.trans (by rw [mul_div_assoc]; exact
    mul_le_mul_of_nonneg_left h₂ (initialPrice_pos _ hb).le)⟩

theorem retainedDensity_nonneg (a : ℝ) (hk : 0 < k) (Y : Block m) :
    0 ≤ retainedDensity a k Y := by
  have h := filterConstant_pos a (show 0 < 2*k by omega)
  have hm : 0 ≤ (𝔼 i, difference Y i^2) := expect_nonneg fun _ _ => sq_nonneg _
  unfold retainedDensity
  positivity

theorem difference_absolute (a : ℝ) (hk : 0 < k) (hT : 0 < T) {S : Block m}
    (hS : ∀ i t, 0 < S i t) (i : Fin m) :
    filterConstant a (2*k) * (difference (rewards a T S) i^2)^k ≤
      S i false/T + S i true/T := by
  have hp : 0 < 2*k := by omega
  rw [← pow_mul, ← (even_two_mul k).pow_abs]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pair_power (reward_nn a T (S i false)) (reward_nn a T (S i true)) _)
    (filterConstant_pos _ hp).le) ?_
  rw [mul_add]
  exact add_le_add (reward_power _ hp hT (hS _ _)) (reward_power _ hp hT (hS _ _))

theorem retainedDensity_le (hm : 0 < m) (a : ℝ) (hk : 0 < k) (hT : 0 < T) {S : Block m}
    (hS : ∀ i t, 0 < S i t) : retainedDensity a k (rewards a T S) ≤ mean S/T := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hv := Allocation.expect_pow_le (x := fun i => difference (rewards a T S) i^2)
    (fun _ => sq_nonneg _) k
  have hu := expect_le_expect (s := univ) (fun i _ => difference_absolute a hk hT hS i)
  rw [← mul_expect, expect_add_distrib, ← expect_div, ← expect_div] at hu
  unfold retainedDensity
  apply (mul_le_mul_of_nonneg_left hv
    (div_nonneg (filterConstant_pos a (show 0 < 2*k by omega)).le (by norm_num))).trans
  unfold mean half
  rw [← add_div] at hu
  rw [div_mul_eq_mul_div, div_right_comm _ 2 T]
  exact div_le_div_of_nonneg_right hu (by norm_num)

end GaussianTilts.Paper.Balanced
