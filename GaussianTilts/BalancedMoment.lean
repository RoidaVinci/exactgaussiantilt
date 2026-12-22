module

public import GaussianTilts.BalancedReward

@[expose] public section

/-! The moment bound is evaluated on each orbit of pair swaps, without
any regularizing term. If all orientations have zero mass the trial fails. -/

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m p k : ℕ}

theorem turn_id (Y : Block m) : turn (fun _ => false) Y = Y := by
  ext i b
  simp [turn]

theorem turn_comp (σ τ : Fin m → Bool) (Y : Block m) :
    turn τ (turn σ Y) = turn (Allocation.toggle σ τ) Y := by
  ext i b
  unfold turn Allocation.toggle
  cases σ i <;> cases τ i <;> cases b <;> rfl

theorem rewards_turn (σ : Fin m → Bool) (a T : ℝ) (S : Block m) :
    rewards a T (turn σ S) = turn σ (rewards a T S) := rfl

theorem difference_turn (σ : Fin m → Bool) (Y : Block m) (i : Fin m) :
    difference (turn σ Y) i = Allocation.sign (σ i) * difference Y i := by
  cases h : σ i <;> simp [difference,turn,Allocation.sign,h]

theorem retainedDensity_turn (σ : Fin m → Bool) (a : ℝ) (k : ℕ) (Y : Block m) :
    retainedDensity a k (turn σ Y) = retainedDensity a k Y := by
  unfold retainedDensity
  have h (i : Fin m) : difference (turn σ Y) i^2 = difference Y i^2 := by
    rw [difference_turn, mul_pow]
    cases h : σ i <;> norm_num [Allocation.sign]
  simp only [h]

theorem spread_turn (σ : Fin m → Bool) (Y : Block m) :
    spread (turn σ Y) = |𝔼 i, Allocation.sign (σ i) * difference Y i| := by
  rw [spread, half, half, ← expect_sub_distrib]
  simp_rw [← difference_turn]
  rfl

theorem moment_nonneg (p : ℕ) (Y : Block m) : 0 ≤ moment p Y :=
  expect_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _

theorem orientation_nonneg (p : ℕ) (Y : Block m) : 0 ≤ orientation p Y :=
  div_nonneg (pow_nonneg (abs_nonneg _) _) (moment_nonneg _ _)

theorem moment_turn (p : ℕ) (σ : Fin m → Bool) (Y : Block m) :
    moment p (turn σ Y) = moment p Y := by
  simp_rw [moment,turn_comp]
  exact Allocation.expect_toggle σ (fun τ => spread (turn τ Y)^p)

theorem moment_zero {Y : Block m} (h : moment p Y = 0) (σ : Fin m → Bool) :
    spread (turn σ Y)^p = 0 := by
  by_contra hσ
  have hpos : 0 < moment p Y := expect_pos'
    (fun _ _ => pow_nonneg (abs_nonneg _) _) ⟨σ,mem_univ _,
      lt_of_le_of_ne (pow_nonneg (abs_nonneg _) _) (Ne.symm hσ)⟩
  exact hpos.ne' h

theorem moment_cancel (p : ℕ) (Y : Block m) :
    orientation p Y * moment p Y = spread Y^p := by
  by_cases h : moment p Y = 0
  · have hh := moment_zero h (fun _ => false)
    rw [turn_id] at hh
    rw [h, mul_zero, hh]
  · exact div_mul_cancel₀ _ h

theorem orientation_mean {Y : Block m} (h : moment p Y ≠ 0) :
    (𝔼 σ, orientation p (turn σ Y)) = 1 := by
  simp_rw [orientation,moment_turn]
  rw [← expect_div]
  exact div_self h

def momentBound (k : ℕ) (Y : Block m) :=
  ((2*k-1).doubleFactorial:ℝ) * ((m:ℝ)^k)⁻¹ * (𝔼 i, difference Y i^2)^k

theorem sharp_moment (hm : 0 < m) (k : ℕ) (Y : Block m) :
    moment (2*k) Y ≤ momentBound k Y := by
  have hmr : 0 < (m:ℝ) := by positivity
  calc
    _ = (𝔼 σ, Allocation.signSum (difference Y) σ^(2*k)) / (m:ℝ)^(2*k) := by
      rw [moment,expect_div]
      refine expect_congr rfl fun σ _ => ?_
      rw [spread_turn, (even_two_mul k).pow_abs, Fintype.expect_eq_sum_div_card, div_pow,
        Fintype.card_fin]
      rfl
    _ ≤ ((2*k-1).doubleFactorial:ℝ) * (∑ i, difference Y i^2)^k / (m:ℝ)^(2*k) :=
      div_le_div_of_nonneg_right (Allocation.fair_moment _ _) (by positivity)
    _ = _ := by
      rw [momentBound, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_pow,
        mul_comm 2 k, pow_mul]
      field_simp

end GaussianTilts.Paper.Balanced
