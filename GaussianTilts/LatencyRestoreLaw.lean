module

public import GaussianTilts.LatencyRestore
public import GaussianTilts.LatencyReciprocal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

variable {X : Type} [MeasurableSpace X]

namespace Plan

theorem restore_win (Y : Plan X) (a : ℕ → Toss X) (x : X) :
    ENNReal.ofReal ((Y.restore a).win x) =
      ∑' j, ENNReal.ofReal ((a j).win x) * ENNReal.ofReal (Y.freq x j) := by
  have hm : Measurable (fun p : ℝ × ℝ => flag (Y.finalBit a (x,p) = true)) :=
    flag_m (((Y.finalBit_m a).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton true))
  rw [restore, encode_win, lintegral_prod _ hm.aemeasurable,
    ← Y.fail_integral x (fun j => ENNReal.ofReal ((a j).win x))]
  refine lintegral_congr fun t => ?_
  cases h : (Y.rule (x,t)).2
  · simp only [finalBit, left,h, Bool.false_eq_true,ite_false]
    exact (a (Y.rule (x,t)).1).win_flag _
  · simp [finalBit,left,h,flag]

theorem restore_M (Y : Plan X) (a : ℕ → Toss X) (x : X) (u : ℝ) :
    (Y.restore a).M x u 0 ≤
      (∫⁻ t, xp (u*Y.chargeAt x t) ∂seedLaw) +
      ∑' j, xp (u*Y.charge x j) * (a j).M x u 0 * ENNReal.ofReal (Y.freq x j) := by
  have hm : Measurable (fun p : ℝ × ℝ => xp (u*Y.finalCost a (x,p))) :=
    (measurable_of_countable (fun n : ℕ => xp (u*n))).comp
      ((Y.finalCost_m a).comp (measurable_const.prodMk measurable_id))
  have h₁ : Measurable (fun t => xp (u*Y.chargeAt x t)) :=
    (measurable_of_countable (fun n : ℕ => xp (u*n))).comp
      (Y.chargeAt_m.comp (measurable_const.prodMk measurable_id))
  rw [restore,encode_M]
  simp only [price_zero]
  rw [lintegral_prod _ hm.aemeasurable,
    ← Y.fail_integral x (fun j => xp (u*Y.charge x j) * (a j).M x u 0),
    ← lintegral_add_left h₁]
  refine lintegral_mono fun t => ?_
  cases h : (Y.rule (x,t)).2
  · simp only [finalCost,left,h,Bool.false_eq_true,ite_false,Nat.cast_add,mul_add,← xp_mul]
    rw [lintegral_const_mul' _ _ (xp_ne_top _)]
    refine le_add_left ?_
    exact mul_le_mul' le_rfl (le_of_eq (lintegral_congr fun r =>
      (price_zero u ((a (Y.rule (x,t)).1).cost (x,r))
        ((a (Y.rule (x,t)).1).bit (x,r))).symm))
  · simp [finalCost,left,h]

end Plan

def reward (b : Bool) : ℝ := if b then 5 else 1
theorem reward_range (b : Bool) : reward b ∈ Icc (1:ℝ) 5 := by
  cases b <;> norm_num [reward]

theorem Toss.reward_integral (a : Toss X) (x : X) :
    (∫ t, reward (a.bit (x,t)) ∂seedLaw) = 1+4*a.win x := by
  let D := {t | a.bit (x,t) = true}
  have h : MeasurableSet D := a.event_m _
  have he (t : ℝ) : reward (a.bit (x,t)) = 1+4*(D.indicator (1:ℝ → ℝ)) t := by
    cases hb : a.bit (x,t) <;> norm_num [D,indicator,reward,hb]
  simp_rw [he]
  have hi : Integrable (D.indicator (1:ℝ → ℝ)) seedLaw := (integrable_const _).indicator h
  rw [integral_add (integrable_const _) (hi.const_mul 4),integral_const_mul,
    integral_indicator_one h]
  simp [D,win]

namespace Profile
variable {a : ℕ → Toss X} {x : X} {Y : Plan X} {u b : ℝ} (h : Profile a x u b (Y.freq x))
include h

theorem restoration :
    (∫ t, reward ((Y.restore (bonus a)).bit (x,t)) ∂seedLaw) =
      1/(1-∑' j, Y.freq x j) := by
  have hs := h.toRare.increment_sum
  have hw : (Y.restore (bonus a)).win x = (1/(1-∑' j, Y.freq x j) - 1)/4 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (Toss.win_nonneg _ _)
      (div_nonneg (hs.nonneg h.toRare.increment_nonneg) (by norm_num))).mp
    have e := hs.div_const 4
    rw [Plan.restore_win, ← e.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i => div_nonneg (h.toRare.increment_nonneg i)
        (by norm_num)) e.summable]
    refine tsum_congr fun j => ?_
    rw [mul_comm,← ENNReal.ofReal_mul (h.nonneg _),h.bonus_win]
  rw [Toss.reward_integral,hw]
  ring

theorem restoration_M (hb : ∀ j, u * Y.charge x j ≤ priceCap b j) :
    (Y.restore (bonus a)).M x u 0 ≤ (∫⁻ t, xp (u*Y.chargeAt x t) ∂seedLaw)+1 := by
  refine (Y.restore_M _ x u).trans (add_le_add le_rfl ?_)
  rw [← chance_total]
  refine tsum_le_tsum fun j => ?_
  rw [mul_comm]
  exact (mul_le_mul' le_rfl (mul_le_mul' (xp_mono (hb j)) le_rfl)).trans (h.paid_M j)

end Profile

end GaussianTilts.Latency.Bounded
