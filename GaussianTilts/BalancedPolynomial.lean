module

public import GaussianTilts.BalancedWord
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! The balance correction by elementary symmetric polynomials.
The same identity will give the correlation bound for the sign likelihood. -/

open Finset Polynomial
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

def elementary (n : ℕ) : ℝ[X] := (1 - X^2)^n

theorem elementary_eq (ε : Word n) :
    elementary n = ∏ i, (C (bit ε i) * X + 1) := by
  rw [prod_bits ε (fun b => C b * X + 1)]
  simp only [map_one, map_neg, elementary]
  congr 1
  ring

theorem elementary_coeff (ε : Word n) (k : ℕ) :
    (elementary n).coeff k = ∑ s ∈ powersetCard k univ, ∏ i ∈ s, bit ε i := by
  rw [elementary_eq ε, prod_add_one, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  simp only [@eq_comm ℕ k s.card]

theorem elementary_expand (n : ℕ) :
    elementary n = ∑ j ∈ range (n+1), C ((-1:ℝ)^j * n.choose j) * X^(2*j) := by
  rw [elementary, sub_eq_neg_add, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, pow_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
    neg_pow]
  ring

theorem elementary_even {j : ℕ} (h : j ≤ n) :
    (elementary n).coeff (2*j) = (-1:ℝ)^j * n.choose j := by
  rw [elementary_expand, finsetSum_coeff, sum_eq_single j]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro k _ hne
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro hne
    exact (hne (mem_range_succ_iff.mpr h)).elim

theorem elementary_weight (a : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (2*n+1), a k * (elementary n).coeff k) =
    ∑ j ∈ range (n+1), a (2*j) * ((-1:ℝ)^j * n.choose j) := by
  simp_rw [elementary_expand, finsetSum_coeff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h : 2*j ∈ range (2*n+1) := by
    rw [mem_range] at hj ⊢
    omega
  simp only [coeff_C_mul_X_pow]
  simp [h]

/-- The common signed product at any fixed set of k positions. -/
theorem product_moment {k : ℕ} {s : Finset (Fin (2*n))} (hs : s.card = k) :
    (𝔼 δ : Word n, ∏ i ∈ s, bit δ i) = (elementary n).coeff k / (2*n).choose k := by
  have hl : k ≤ 2*n := by simpa [hs] using card_le_univ s
  have hp : (0 : ℝ) < (2*n).choose k := by exact_mod_cast Nat.choose_pos hl
  rw [eq_div_iff hp.ne', mul_comm]
  calc
    _ = ∑ _t ∈ powersetCard k (univ : Finset (Fin (2*n))), 𝔼 δ : Word n, ∏ i ∈ s, bit δ i := by
      simp [card_powersetCard]
    _ = ∑ t ∈ powersetCard k (univ : Finset (Fin (2*n))), 𝔼 δ : Word n, ∏ i ∈ t, bit δ i :=
      sum_congr rfl fun _ ht => exchangeable_prod (hs.trans (mem_powersetCard.mp ht).2.symm)
    _ = (elementary n).coeff k := by
      rw [← expect_sum_comm]
      simp_rw [← elementary_coeff _ k]
      exact Fintype.expect_const _

theorem homogeneous (ε : Word n) (q : ℝ) (k : ℕ) :
    (𝔼 δ : Word n, ∑ s ∈ powersetCard k univ, ∏ i ∈ s, (q * bit ε i * bit δ i)) =
      (q^k * ((elementary n).coeff k / (2*n).choose k)) * (elementary n).coeff k := by
  rw [expect_sum_comm, elementary_coeff ε k, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hc := (mem_powersetCard.mp hs).2
  simp only [prod_mul_distrib, prod_const, hc, ← mul_expect, product_moment hc]
  rw [← elementary_coeff ε k]
  ring

theorem balance_polynomial : BalancedPolynomial := by
  intro n ε q
  simp_rw [add_comm (1:ℝ), prod_add_one]
  conv_lhs =>
    arg 2
    ext δ
    rw [sum_powerset]
  rw [expect_sum_comm]
  simp only [card_univ, Fintype.card_fin, homogeneous]
  rw [elementary_weight (fun k => q^k * ((elementary n).coeff k / (2*n).choose k))]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range_succ_iff.mp hj
  rw [elementary_even h]
  have hsq : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc
    _ = ((-1:ℝ)^j)^2 * ((n.choose j : ℝ)^2 / ((2*n).choose (2*j) : ℝ) * q^(2*j)) := by ring
    _ = _ := by rw [hsq, one_mul]

end GaussianTilts.Paper.Balanced
