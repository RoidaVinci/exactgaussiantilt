module

public import GaussianTilts.PoolLevelCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {T s : ℝ} {F : Type} [MeasurableSpace F]
    {μ : Measure F} [IsProbabilityMeasure μ] {Y : F → ℝ} {c : F → ℕ}

theorem chance_start (p : Plan) (μ : Measure F) [IsProbabilityMeasure μ] (T : ℝ)
    (hY : ∀ x, 0 < Y x) :
    p.weightedChance 0 T Y μ =
      ∫⁻ x, ENNReal.ofReal (Y x * markFilter p.a T 0 1 (Y x)) ∂μ := by
  unfold weightedChance
  refine lintegral_congr fun x => ?_
  simp [chance,keep,ENNReal.ofReal_mul (hY x).le]

theorem chance_full (p : Plan) (μ : Measure F) [IsProbabilityMeasure μ] (T : ℝ)
    (Y : F → ℝ) (hj : j ≠ 0) (hq : ¬p.pair j) :
    p.weightedChance j T Y μ = volumeScore μ Y := by
  simp [weightedChance,chance,keep,hj,hq,volumeScore]

theorem pairBill_m (a T : ℝ) (hY : Measurable Y) :
    Measurable (fun v : F × F => pairBill a T (Y v.1) (Y v.2)) :=
  measurable_const.mul (((reward_m _ measurable_const (hY.comp measurable_fst)).sub
    (reward_m _ measurable_const (hY.comp measurable_snd))).pow_const _)

theorem pairRate_m (a T : ℝ) (hY : Measurable Y) :
    Measurable (fun v : F × F => pairRate a T (Y v.1) (Y v.2)) :=
  (measurable_const.mul (pairBill_m a T hY)).div
    ((hY.comp measurable_fst).add (hY.comp measurable_snd))

theorem pairBill_half (a : ℝ) (hT : 0 < T) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal s * ENNReal.ofReal (pairRate a T s t) +
      ENNReal.ofReal t * ENNReal.ofReal (pairRate a T t s) =
    2 * ENNReal.ofReal (pairBill a T s t) := by
  rw [← ENNReal.ofReal_mul hs.le,← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_add (mul_nonneg hs.le (pairRate_valid a hT hs ht).1)
      (mul_nonneg ht.le (pairRate_valid a hT ht hs).1)]
  have he := pairRate_average a T hs ht
  rw [show s*pairRate a T s t + t*pairRate a T t s = 2*pairBill a T s t by linarith,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]

theorem pairBill_integral (g : Good μ Y T) (a : ℝ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x) * ENNReal.ofReal (pairRate a T (Y x) (Y y)) ∂μ ∂μ) =
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (pairBill a T (Y x) (Y y)) ∂μ ∂μ := by
  let v := fun z : F × F => ENNReal.ofReal (Y z.1) *
    ENNReal.ofReal (pairRate a T (Y z.1) (Y z.2))
  let b := fun z : F × F => ENNReal.ofReal (pairBill a T (Y z.1) (Y z.2))
  have hv : Measurable v :=
    (g.ms.comp measurable_fst).ennreal_ofReal.mul (pairRate_m a T g.ms).ennreal_ofReal
  have hb : Measurable b := (pairBill_m a T g.ms).ennreal_ofReal
  refine (lintegral_prod v hv.aemeasurable).symm.trans
    (Eq.trans ?_ (lintegral_prod b hb.aemeasurable))
  apply (ENNReal.mul_right_inj (show (2:ℝ≥0∞) ≠ 0 by norm_num) (by norm_num)).mp
  calc
    _ = (∫⁻ z, v z + v z.swap ∂μ.prod μ) := by
      rw [two_mul,lintegral_add_left hv,MeasureTheory.lintegral_prod_swap]
    _ = _ := by
      rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
      exact lintegral_congr fun _ => pairBill_half a g.t (g.pos _) (g.pos _)

theorem chance_pair (p : Plan) (g : Good μ Y T) (hj : j ≠ 0) (hq : p.pair j) :
    p.weightedChance j T Y μ =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (pairBill p.a T (Y x) (Y y)) ∂μ ∂μ := by
  rw [← pairBill_integral g]
  unfold weightedChance
  refine lintegral_congr fun x => ?_
  simp only [chance,keep,hj,ite_false,hq,ite_true]
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
