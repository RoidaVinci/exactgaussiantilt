module

public import GaussianTilts.ProgramAllocation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Allocation.Operations
variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}

/-! We retain the full increments in the allocated state. The law of a
successful reverse state followed by one independent forward replay has
exactly the weight needed for allocation. This avoids changing the moment
exponent of any recursively used procedure. -/

variable (M : Operations Z F R)

def replayWork (a : R × F) :=
  (Prod.fst ⁻¹' M.ok).indicator
    (fun t : R × F => M.forwardWork (M.state t.1) t.2) a

theorem replayWork_measurable : Measurable M.replayWork :=
  (M.measurableForwardWork.comp ((M.measurableState.comp measurable_fst).prodMk
    measurable_snd)).indicator (M.measurableOK.preimage measurable_fst)

theorem replayWork_ok {w : R} (hw : w ∈ M.ok) (t : F) :
    M.replayWork (w,t) = M.forwardWork (M.state w) t :=
  Set.indicator_of_mem (show (w,t) ∈ Prod.fst ⁻¹' M.ok from hw) _

theorem replayWork_fail {w : R} (hw : w ∉ M.ok) (t : F) : M.replayWork (w,t) = 0 :=
  Set.indicator_of_notMem (show (w,t) ∉ Prod.fst ⁻¹' M.ok from hw) _

def replayCost (ν : Measure R) (μ : Measure F) (r : ℝ) :=
  queryCost (ν.prod μ) M.replayWork r

theorem replayCost_pow (ν : Measure R) (μ : Measure F) [SFinite μ] (hr : 0 < r) :
    M.replayCost ν μ r ^ r = ∫⁻ w in M.ok, M.forwardMoment μ r (M.state w) ∂ν := by
  have hm : Measurable (fun z => (M.replayWork z : ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp M.replayWork_measurable
  rw [replayCost, queryCost_pow _ _ hr,queryMoment,lintegral_prod _ hm.aemeasurable,
    ← lintegral_indicator M.measurableOK]
  refine lintegral_congr fun w => ?_
  by_cases h : w ∈ M.ok
  · simp only [M.replayWork_ok h, Set.indicator_of_mem h]
    rfl
  · simp [M.replayWork_fail h,h,ENNReal.zero_rpow_of_pos hr]

variable {M} [IsProbabilityMeasure μ]

theorem ReverseLaw.state_lintegral (hR : M.ReverseLaw P μ ν)
    {v : Z → ℝ≥0∞} (hv : Measurable v) :
    ENNReal.ofReal M.K * (∫⁻ w in M.ok, v (M.state w) ∂ν) =
      ∫⁻ z, M.scoreMean μ z * v z ∂P := by
  have hf : Measurable fun p : Z × ℝ => v p.1 := hv.comp measurable_fst
  have he := hR.lintegral hf
  change (∫⁻ w in M.ok, v (M.state w) ∂ν) =
    ∫⁻ p, M.density p * v p.1 ∂P.prod μ at he
  rw [he, lintegral_prod (fun p => M.density p * v p.1) (M.measurableDensity.mul (hv.comp
    measurable_fst)).aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [scoreMean,← lintegral_mul_const _ (M.measurableScoreAt z).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [← mul_assoc,density,← ENNReal.ofReal_mul M.kPos.le,
    mul_div_cancel₀ _ M.kPos.ne']

theorem ReverseLaw.weighted_exact (hR : M.ReverseLaw P μ ν) (hr : 0 < r) :
    M.weightedForward P μ r = ENNReal.ofReal M.K ^ (1/r) * M.replayCost ν μ r := by
  have he := hR.state_lintegral (M.forwardMoment_measurable μ r)
  rw [← replayCost_pow _ _ _ hr] at he
  rw [weightedForward,load, ← he, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    one_div, ENNReal.rpow_rpow_inv hr.ne']

theorem ReverseLaw.weighted_le (hR : M.ReverseLaw P μ ν) (hr : 1 ≤ r) :
    M.weightedForward P μ r ≤ ENNReal.ofReal M.K * M.replayCost ν μ r := by
  have hp : 0 < r := by linarith
  rw [hR.weighted_exact hp]
  refine mul_le_mul_left ?_ _
  have hk : 1 ≤ ENNReal.ofReal M.K :=
    ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_mono M.kLower)
  exact (ENNReal.rpow_le_rpow_of_exponent_le hk (div_le_self zero_le_one hr)).trans_eq
    (ENNReal.rpow_one _)

end Allocation.Operations
end GaussianTilts
