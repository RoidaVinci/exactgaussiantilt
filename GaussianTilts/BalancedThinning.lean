module

public import GaussianTilts.BalancedFilter
public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m k : ℕ} {a T K b Δ A W : ℝ} {S : Block m}

theorem mean_turn (σ : Fin m → Bool) (S : Block m) : mean (turn σ S) = mean S := by
  unfold mean half
  rw [← expect_add_distrib, ← expect_add_distrib]
  congr 1
  refine expect_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [turn,h,add_comm]

theorem mean_nonneg (hS : ∀ i t, 0 < S i t) : 0 ≤ mean S :=
  div_nonneg (add_nonneg (expect_nonneg fun i _ => (hS i false).le)
    (expect_nonneg fun i _ => (hS i true).le)) (by norm_num)

theorem original_identity (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) (hb : 0 < b)
    (hΔ : 0 < Δ) (hle : Δ ≤ b) (hS : ∀ i t, 0 < S i t) (hW : price a b Δ m k ≤ W)
    (hA : previous b (rewards a T S) ≤ A) :
    let Y := rewards a T S
    let I := increment b Δ A Y
    let ρ := orientation (2*k) Y
    let q := T*I / (W*ρ*mean S)
    ValidTest q ∧ W*mean S*ρ*q = T*I := by
  have hh := (positive_envelope m k hm hk a T b Δ A S hT hb hΔ hle hS hA).2.2.1
  have hn : 0 ≤ T * increment b Δ A (rewards a T S) := mul_nonneg hT.le (le_max_right _ _)
  have h := safe_div hn (((le_div_iff₀' hT).mp hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (orientation_nonneg _ _))
      (mean_nonneg hS)))
  dsimp only
  rw [mul_right_comm W (mean S)]
  exact h

theorem accepted_law : SameAcceptedLaw := by
  intro m k hm hk a T b Δ K W S hT hb hΔ hle hK hS hW r A
  dsimp only
  intro hA
  have hS' (σ : Fin m → Bool) (i t) : K ≤ turn σ S i t := hS i _
  have old (σ : Fin m → Bool) :=
    original_identity hm hk hT hb hΔ hle (S := turn σ S) (fun i t => hK.trans_le (hS' σ i t))
      hW (hA σ)
  have new (σ : Fin m → Bool) :=
    (accepted_thinned m k hm hk a T b Δ K W (turn σ S) hT hb hΔ hle hK (hS' σ) hW r).2.2.2.2
      (A σ) (hA σ)
  have ht (σ : Fin m → Bool) : retained a T b K (turn σ S) r = retained a T b K S r := by
    rw [thinned_turn a b hT hK hS, thinned_weight a b hT hK hS]
  simp only [mean_turn] at old
  simp only [ht,rewards_turn,retainedDensity_turn] at new
  refine ⟨fun σ => ⟨(old σ).1,(new σ).1⟩, fun test => ⟨?_,?_⟩⟩
  · rw [mul_expect,mul_expect]
    refine expect_congr rfl fun σ _ => ?_
    rw [← mul_assoc, ← mul_assoc, (old σ).2, mul_assoc]
  · rw [mul_expect,mul_expect]
    refine expect_congr rfl fun σ _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact (congrArg (· * test σ) (new σ).2).trans (mul_assoc _ _ _)

theorem cost_comparison : SavedWork := by
  intro Ω _ μ attempts length extra cost used
  refine lintegral_mono fun ω => pow_le_pow_left₀ bot_le ?_ _
  exact Nat.cast_le.mpr (sum_le_sum fun j _ =>
    Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ (used ω j))) _)

theorem lemma22 : EarlyRejection :=
  ⟨accepted_initial,accepted_thinned,accepted_law,cost_comparison⟩

end GaussianTilts.Paper.Balanced
