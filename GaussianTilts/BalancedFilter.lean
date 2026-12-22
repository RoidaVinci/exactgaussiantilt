module

public import GaussianTilts.BalancedMarkedRecord

@[expose] public section

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m k : ℕ} {a T K b Δ A W : ℝ} {S Y : Block m}

theorem accepted_initial : InitialFilterLaw := by
  intro m hm a T b W S hT hb hS hW
  dsimp only
  have hi := (initial_envelope m hm a T b S hT hb hS).1
  have hu : 0 ≤ initialReward a T S := expect_nonneg fun _ _ => reward_nn _ _ _
  have hd := mul_nonneg (filterConstant_pos a one_pos).le hu
  have hx := safe_div (show 0 ≤ cap b (initialReward a T S) from
    le_min zero_le_one (div_nonneg hu hb.le)) (hi.trans (mul_le_mul_of_nonneg_right hW hd))
  have hw : (𝔼 i, S i * markFilter a T 0 1 (S i)) =
      T * (filterConstant a 1 * initialReward a T S) := by
    simp_rw [mark_weight _ _ _ _ (hS _), sub_zero, pow_one, ← mul_expect]
    exact mul_assoc _ _ _
  refine ⟨fun i => mark_valid one_pos hT (hS i) le_rfl (reward_nn _ _ _),hw,hx.1,?_⟩
  rw [hw]
  nth_rw 2 [← hx.2]
  ring

theorem envelope_dominated (hm : 0 < m) (hk : 0 < k) (hb : 0 < b) (hΔ : 0 < Δ)
    (hle : Δ ≤ b) (hY : ∀ i t, 0 ≤ Y i t) (hW : price a b Δ m k ≤ W)
    (hA : previous b Y ≤ A) :
    increment b Δ A Y ≤ W * orientation (2*k) Y * retainedDensity a k Y :=
  (increment_envelope hm hk a hb hΔ hle hY hA).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (orientation_nonneg _ _))
      (retainedDensity_nonneg _ hk _))

theorem accepted_thinned : FilterLaw := by
  intro m k hm hk a T b Δ K W S hT hb hΔ hle hK hS hW r
  dsimp only
  have hpos (i t) := hK.trans_le (hS i t)
  have hy := all_rewards a hT hK hS
  refine ⟨fun i t => mark_valid (by omega) hT (hpos i t) (reward_nn _ _ _) (hy i t),
    fun i => (pair_identity _ hy i).1, fun L => (list_identity hk _ L).1,
    thinned_turn a b hT hK hS r, fun A hA => ?_⟩
  have hn (i t) : 0 ≤ rewards a T S i t := reward_nn _ _ _
  have hx := safe_div (le_max_right _ _) (envelope_dominated hm hk hb hΔ hle hn hW hA)
  refine ⟨hx.1, ?_⟩
  rw [thinned_weight a b hT hK hS r]
  split
  · rename_i ht
    rw [shortcut hm hb (fun i t => ht.trans (hy i t)) hA]
    ring
  · calc
      _ = T * ((W * orientation (2*k) (rewards a T S) * retainedDensity a k (rewards a T S)) *
          (increment b Δ A (rewards a T S) /
            (W * orientation (2*k) (rewards a T S) * retainedDensity a k (rewards a T S)))) := by ring
      _ = _ := congrArg (T * ·) hx.2

end GaussianTilts.Paper.Balanced
