module

public import GaussianTilts.LatencyRestart

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Bounded Allocation.Restart

/-! A one-trial exponential moment and a success lower bound suffice.
The smaller exponent below absorbs every failed trial. -/

namespace Retry
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Set X} {w : X → ℕ} {u v : ℝ}

theorem chord (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (a : ℝ) :
    xp (u*a) ≤ 1 + ENNReal.ofReal (u/v) * xp (v*a) := by
  have ht : 0 ≤ u/v := div_nonneg hu hv.le
  have h := convexOn_exp.2 (mem_univ (v*a)) (mem_univ 0) ht
    (sub_nonneg.mpr ((div_le_one hv).mpr huv)) (by ring)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    ← mul_assoc,div_mul_cancel₀ _ hv.ne',smul_eq_mul,smul_eq_mul,exp_zero,mul_one] at h
  have he : exp (u*a) ≤ 1 + (u/v)*exp (v*a) := by linarith
  have he' := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add zero_le_one (mul_nonneg ht (exp_pos _).le),
    ENNReal.ofReal_one,ENNReal.ofReal_mul ht] at he'
  exact he'

theorem shrink (μ : Measure X) [IsProbabilityMeasure μ] (w : X → ℕ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) :
    (∫⁻ x, charge w u x ∂μ) ≤ 1 +
      ENNReal.ofReal (u/v) * (∫⁻ x, charge w v x ∂μ) := by
  have h := lintegral_mono (μ:=μ) (fun x => chord hu huv hv (w x))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

theorem balance {a b p δ : ℝ≥0∞} (hf : p ≠ ⊤)
    (hp : p ≤ a) (hd : 2*δ ≤ p) (hc : a+b ≤ 1+δ) :
    a+2*b ≤ 2 := by
  refine ENNReal.le_of_add_le_add_right hf ?_
  calc
    a+2*b+p = a+b+(p+b) := by ring
    _ ≤ (1+δ)+(1+δ) := add_le_add hc ((add_le_add_left hp b).trans hc)
    _ = 2 + 2*δ := by ring
    _ ≤ _ := add_le_add_right hd 2

theorem restart (hE : MeasurableSet E) (hw : Measurable w) (hs : μ E ≠ 0)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v)
    (h : 2 * (ENNReal.ofReal (u/v) * (∫⁻ x, charge w v x ∂μ)) ≤ μ E) :
    (∫⁻ t, xp (u*count E w t) ∂stream μ) ≤ 2 := by
  refine work_bound hE hw hs (balance (measure_ne_top μ E) ?_ h ?_)
  · rw [← setLIntegral_one]
    exact lintegral_mono fun _ => xp_one (mul_nonneg hu (Nat.cast_nonneg _))
  · rw [lintegral_add_compl _ hE]
    exact shrink μ w hu huv hv

end Retry

end GaussianTilts.Latency
