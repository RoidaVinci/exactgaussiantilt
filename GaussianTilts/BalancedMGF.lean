module

public import GaussianTilts.BalancedPolynomial
public import GaussianTilts.LocalHyperbolic

@[expose] public section

/-! The double-factor balance correction is at most a geometric sum.
This avoids both the comparison with a discrete Gaussian and a divisibility
condition on half the number of slots. -/

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

theorem coefficient_le_one {j : ℕ} (h : j ≤ n) :
    (n.choose j : ℝ)^2 / ((2*n).choose (2*j) : ℝ) ≤ 1 := by
  have hpos : 0 < ((2*n).choose (2*j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*j ≤ 2*n)
  rw [div_le_iff₀ hpos, one_mul]
  have hnat : (n.choose j)^2 ≤ (2*n).choose (2*j) := by
    rw [two_mul n, Nat.add_choose_eq, sq]
    exact single_le_sum (f := fun ij : ℕ × ℕ => n.choose ij.1 * n.choose ij.2)
      (fun _ _ => Nat.zero_le _) (show (j,j) ∈ antidiagonal (2*j) by simp [two_mul])
  exact_mod_cast hnat

theorem correction_le_geom (n : ℕ) (q : ℝ) :
    correction n q ≤ ∑ j ∈ range (n+1), (q^2)^j := by
  refine sum_le_sum fun j hj => ?_
  rw [pow_mul]
  exact mul_le_of_le_one_left (by positivity) (coefficient_le_one (mem_range_succ_iff.mp hj))

theorem correction_tanh_le (n : ℕ) (x : ℝ) :
    correction n (tanh x) ≤ cosh x^2 := by
  have hc := cosh_pos x
  have hh : cosh x^2 * (1 - tanh x^2) = 1 := by
    rw [tanh_eq_sinh_div_cosh, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
    exact cosh_sq_sub_sinh_sq x
  have ht : 0 < 1 - tanh x^2 :=
    pos_of_mul_pos_right (by rw [hh]; exact one_pos) (sq_nonneg (cosh x))
  apply (correction_le_geom n (tanh x)).trans
  rw [← mul_le_mul_iff_left₀ ht, geom_sum_mul_neg, hh]
  exact sub_le_self _ (by positivity)

theorem exp_sign (x b : ℝ) (hb : b = 1 ∨ b = -1) :
    exp (x * b) = cosh x * (1 + tanh x * b) := by
  rw [tanh_eq_sinh_div_cosh, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (cosh_pos x).ne']
  rcases hb with rfl|rfl
  · rw [mul_one, mul_one, cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, cosh_sub_sinh]

theorem mgf_identity (ε : Word n) (s : ℝ) :
    (𝔼 δ : Word n, exp (s * corr ε δ)) =
      cosh (s/(2*n))^(2*n) * correction n (tanh (s/(2*n))) := by
  rw [← balance_polynomial n ε, mul_expect]
  refine expect_congr rfl fun δ _ => ?_
  let x := s/(2*(n:ℝ))
  have hs : s * corr ε δ = ∑ i, x * (bit ε i * bit δ i) := by
    rw [← mul_sum, corr]
    unfold x
    ring
  rw [hs, Real.exp_sum]
  calc
    _ = ∏ i, (cosh x * (1 + tanh x * bit ε i * bit δ i)) := by
      refine prod_congr rfl fun i _ => ?_
      rw [exp_sign x (bit ε i * bit δ i) (by
        rcases bit_mem ε i with h|h <;> rcases bit_mem δ i with h'|h' <;> norm_num [h,h']),
        mul_assoc (tanh x)]
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem sign_mgf : BalancedMGF := by
  intro n _ ε s
  let x := s/(2*(n:ℝ))
  rw [mgf_identity]
  calc
    _ ≤ cosh x^(2*n) * cosh x^2 :=
      mul_le_mul_of_nonneg_left (correction_tanh_le _ _) (pow_nonneg (cosh_pos _).le _)
    _ = exp (((2*n+2:ℕ):ℝ) * log (cosh x)) := by
      rw [exp_natCast_mul, exp_log (cosh_pos _), pow_add]
    _ ≤ exp (((2*n+2:ℕ):ℝ) * (x^2/2)) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Local.log_cosh_le _) (by positivity))
    _ = _ := by
      unfold x
      push_cast
      congr 1
      ring

end GaussianTilts.Paper.Balanced
