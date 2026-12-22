module

public import GaussianTilts.StepLoadMoment
public import GaussianTilts.LocalCosts

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Step

/-! Weighted work in one short forward record. Pilot work is charged at
every candidate. Only a flagged candidate pays the local work. -/

open Allocation (Operations queryCost queryCost_add)

def stepFactor (r : ℝ) :=
  (1+stepMoment)*(lossRate+1)*(1+Local.forwardFactor r (4*r))

theorem stepFactor_base (r : ℝ) : 1+stepMoment ≤ stepFactor r := by
  have := stepMoment_nonneg
  exact (le_mul_of_one_le_right (show 0 ≤ 1+stepMoment by positivity)
    (le_add_of_nonneg_left lossRate_pos.le)).trans
      (le_mul_of_one_le_right (by have := lossRate_pos; positivity)
        (le_add_of_nonneg_right (Local.forwardFactor_nonneg r (4*r))))

theorem stepFactor_ge (r : ℝ) : 1 ≤ stepFactor r :=
  (le_add_of_nonneg_right stepMoment_nonneg).trans (stepFactor_base r)

theorem stepFactor_bound (r n : ℝ) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) :
    (1+stepMoment) * (L+(lossRate+1)*Real.exp (-(√n)/(256*r)) *
      (B + Local.forwardFactor r (4*r))) ≤
    stepFactor r*L + stepFactor r*Real.exp (-(√n)/(256*r))*(1+B) := by
  have hm := stepMoment_nonneg
  have hp := lossRate_pos
  have hf := Local.forwardFactor_nonneg r (4*r)
  rw [mul_add (1+stepMoment)]
  refine add_le_add (mul_le_mul_of_nonneg_right (stepFactor_base r) hL) ?_
  have h : B + Local.forwardFactor r (4*r) ≤
      (1+Local.forwardFactor r (4*r))*(1+B) := by nlinarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (show 0 ≤ (lossRate+1)*Real.exp (-(√n)/(256*r)) by positivity))
    (show 0 ≤ 1+stepMoment by positivity)).trans_eq ?_
  unfold stepFactor
  ring

namespace Sensor

variable {d m : ℕ} {Ω U V R : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace R] (p : Sensor d Ω) {M : Operations (Space d) U V}
  {N : Operations (Space d) (Tape d Ω U m) R}
  {μ : Measure Ω} {η : Measure U} {ν : Measure V}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  {G : Space d → ℝ} {r B n L : ℝ} {a : Space d → Tape d Ω U m → ℕ}

theorem mixed_forward (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hflag : (∫ z, p.flag z ∂law d μ) ≤ lossRate*Real.exp (-n/64))
    (hB : 0 ≤ B) (he : Local.Estimate M η ν G r B)
    (hL : 0 ≤ L) (ha : Measurable (Function.uncurry a))
    (hc : ∀ w, queryCost (tapeLaw d μ m η) (a w) r ≤ ENNReal.ofReal L)
    (hw : N.forwardWork = fun w t => a w t + p.triggered M w t) :
    eLpNorm (N.forwardCost (tapeLaw d μ m η) r) (ENNReal.ofReal (2*r)) (gaussian d) ≤
      ENNReal.ofReal (L+(lossRate+1)*Real.exp (-(√n)/(256*r)) *
        (B + Local.forwardFactor r (4*r))) := by
  have hp := lossRate_pos
  have hf := add_nonneg hB (Local.forwardFactor_nonneg r (4*r))
  have htrigger := p.triggered_cost (m:=m) hr hn hflag hf (he.forward (4*r) (by linarith))
  refine Local.split_cost (N.forwardCost_measurable (tapeLaw d μ m η) (zero_lt_one.trans_le hr))
    hL (by positivity) (by linarith) ?_ htrigger
  intro w
  rw [Operations.forwardCost,hw]
  have h₁ : Measurable (a w) := ha.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (p.triggered M w (m:=m)) :=
    (p.triggered_meas M).comp (measurable_const.prodMk measurable_id)
  exact (queryCost_add _ h₁ h₂ hr).trans (add_le_add (hc w) le_rfl)

theorem weighted_forward (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hflag : (∫ z, p.flag z ∂law d μ) ≤ lossRate*Real.exp (-n/64))
    (hB : 0 ≤ B) (he : Local.Estimate M η ν G r B)
    (hL : 0 ≤ L) (ha : Measurable (Function.uncurry a))
    (hc : ∀ w, queryCost (tapeLaw d μ m η) (a w) r ≤ ENNReal.ofReal L)
    (hs : N.S = p.forward n M.S)
    (hw : N.forwardWork = fun w t => a w t + p.triggered M w t) :
    N.weightedForward (gaussian d) (tapeLaw d μ m η) r ≤
      ENNReal.ofReal (stepFactor r*L + stepFactor r*Real.exp (-(√n)/(256*r))*(1+B)) := by
  obtain ⟨hi,hm⟩ := p.forward_power μ he hs
  have h := p.mixed_forward hr hn hflag hB he hL ha hc hw
  exact (Operations.weighted_moment_bound (by norm_num : (2:ℝ) ≤ 9/4) hi hm
    stepMoment_nonneg hr h).trans (ENNReal.ofReal_mono (stepFactor_bound r n hL hB))

end Sensor

end GaussianTilts.Step
