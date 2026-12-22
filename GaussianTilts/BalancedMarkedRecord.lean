module

public import GaussianTilts.BalancedList
public import GaussianTilts.BalancedEnvelope

@[expose] public section

/-! The marked record and its paired neighbor. Once the thinned weight
has been computed, it is independent of the orientations. -/

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m k p : ℕ} {a T s y₀ K b : ℝ} {S Y : Block m}

theorem mark_valid (hp : 0 < p) (hT : 0 < T) (hs : 0 < s)
    (hy : 0 ≤ y₀) (hle : y₀ ≤ reward a T s) : ValidTest (markFilter a T y₀ p s) := by
  have hz := sub_nonneg.mpr hle
  have hc := filterConstant_pos a hp
  unfold markFilter
  refine ⟨by positivity, ?_⟩
  rw [mul_assoc, ← le_div_iff₀' (div_pos hT hs), one_div, inv_div]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz (sub_le_self _ hy) p) hc.le).trans (reward_power a hp hT hs)

theorem mark_weight (a T y₀ : ℝ) (p : ℕ) (hs : 0 < s) :
    s * markFilter a T y₀ p s = T * filterConstant a p * (reward a T s - y₀)^p := by
  rw [markFilter, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hs.ne']

theorem pair_identity (p : ℕ) (hy : ∀ i t, y₀ ≤ Y i t) (i : Fin m) :
    ValidTest (pairFilter y₀ p Y i) ∧
      ((Y i false - y₀)^p + (Y i true - y₀)^p) * pairFilter y₀ p Y i = |difference Y i|^p := by
  have hh := pair_power (sub_nonneg.mpr (hy i false)) (sub_nonneg.mpr (hy i true)) p
  rw [sub_sub_sub_cancel_right] at hh
  exact safe_div (pow_nonneg (abs_nonneg _) _) hh

theorem all_rewards (a : ℝ) (hT : 0 < T) (hK : 0 < K) (hS : ∀ i t, K ≤ S i t)
    (i : Fin m) (t : Bool) : reward a T K ≤ rewards a T S i t :=
  reward_mono a hT hK (hS i t)

theorem paired_weight (a : ℝ) (k : ℕ) (hT : 0 < T) (hK : 0 < K)
    (hS : ∀ i t, K ≤ S i t) (i : Fin m) :
    pairWeight a T (reward a T K) k S i =
      T * filterConstant a (2*k)/2 * |difference (rewards a T S) i|^(2*k) := by
  rw [pairWeight, mark_weight _ _ _ _ (hK.trans_le (hS i false)),
    mark_weight _ _ _ _ (hK.trans_le (hS i true)),
    ← (pair_identity (2*k) (all_rewards a hT hK hS) i).2]
  unfold rewards
  ring

theorem thinned_weight (a b : ℝ) (hT : 0 < T) (hK : 0 < K)
    (hS : ∀ i t, K ≤ S i t) (r : Fin k) :
    retained a T b K S r =
      if b ≤ reward a T K then 0 else T*retainedDensity a k (rewards a T S) := by
  dsimp only [retained]
  split
  · rfl
  · simp_rw [paired_weight a k hT hK hS, mul_assoc (T * filterConstant a (2*k) / 2),
      ← mul_expect, list_retained]
    unfold retainedDensity
    ring

theorem thinned_turn (a b : ℝ) (hT : 0 < T) (hK : 0 < K)
    (hS : ∀ i t, K ≤ S i t) (r : Fin k) (σ : Fin m → Bool) :
    retained a T b K (turn σ S) r =
      if b ≤ reward a T K then 0 else T*retainedDensity a k (rewards a T S) := by
  rw [thinned_weight a b hT hK (S := turn σ S) (fun i _ => hS i _),
    rewards_turn, retainedDensity_turn]

theorem shortcut (hm : 0 < m) (hb : 0 < b) (hY : ∀ i t, b ≤ Y i t)
    {Δ A : ℝ} (hA : previous b Y ≤ A) : increment b Δ A Y = 0 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hs (t : Bool) : cap b (half Y t) = 1 := by
    apply Allocation.capped_above hb
    simpa [half] using expect_le_expect (s := univ) (fun i _ => hY i t)
  rw [previous, hs, hs] at hA
  have ht : cap (b+Δ) (mean Y) ≤ 1 := min_le_left _ _
  exact max_eq_right (by linarith : cap (b+Δ) (mean Y) - A ≤ 0)

end GaussianTilts.Paper.Balanced
