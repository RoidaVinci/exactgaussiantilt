module

public import GaussianTilts.StepSelect
public import GaussianTilts.StepForward
public import GaussianTilts.AllocConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Step.Sensor

/-! Query counts for the optional forward record in a short segment. Both
counts are zero off the request event, including during central reversal. -/

open Allocation (Operations queryCost queryCost_pow queryMoment)

variable {d m : ℕ} {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
  (p : Sensor d Ω) (M : Operations (Space d) U V)
  {μ : Measure Ω} {η : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  {r : ℝ}

def triggered (w : Space d) : Tape d Ω U m → ℕ :=
  {t : Tape d Ω U m | (w,t.1) ∈ p.request}.indicator (fun t => M.forwardWork w t.2.2)

def centralTriggered : CentralTape d Ω m U → ℕ :=
  {t : CentralTape d Ω m U | p.selected t.1 none ∈ p.request}.indicator
    (fun t => M.forwardWork (p.selected t.1 none).1 t.2)

theorem triggered_meas : Measurable (Function.uncurry (p.triggered M (m:=m))) := by
  have hp : MeasurableSet {z : Space d × Tape d Ω U m | (z.1,z.2.1) ∈ p.request} :=
    p.request_meas.preimage (measurable_fst.prodMk measurable_snd.fst)
  have h := (M.measurableForwardWork.comp (measurable_fst.prodMk
    (show Measurable (fun z : Space d × Tape d Ω U m => z.2.2.2) from
      measurable_snd.snd.snd))).indicator hp
  exact h

theorem centralTriggered_meas : Measurable (p.centralTriggered M (m:=m)) := by
  have hp : Measurable (fun z : CentralTape d Ω m U => p.selected z.1 none) :=
    (measurable_pi_apply none).comp (p.selected_meas.comp measurable_fst)
  exact (M.measurableForwardWork.comp
    (hp.fst.prodMk measurable_snd)).indicator (p.request_meas.preimage hp)

/-- Request probability at a fixed distinguished candidate. -/
def chance (μ : Measure Ω) (w : Space d) :=
  ∫⁻ y, ENNReal.ofReal (p.flag (w,y)) ∂μ

theorem chance_meas (μ : Measure Ω) [SFinite μ] : Measurable (p.chance μ) :=
  p.flag_meas.ennreal_ofReal.lintegral_prod_right'

theorem chance_le (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Space d) :
    p.chance μ w ≤ 1 := by
  refine (lintegral_mono (fun y => ENNReal.ofReal_mono (p.flag_le (w,y)))).trans_eq ?_
  simp

theorem triggered_pow (w : Space d) (t : Tape d Ω U m) (hr : 0 < r) :
    (p.triggered M w t : ℝ≥0∞)^r =
      ENNReal.ofReal (p.flag (w,t.1)) * (M.forwardWork w t.2.2 : ℝ≥0∞)^r := by
  unfold triggered flag
  by_cases h : (w,t.1) ∈ p.request
  · simp [h]
  · simp [h,ENNReal.zero_rpow_of_pos hr]

theorem triggered_cost_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (η : Measure U) [IsProbabilityMeasure η] (hr : 0 < r) :
    Measurable (fun w => queryCost (tapeLaw d μ m η) (p.triggered M w) r) := by
  have h := (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp
    (p.triggered_meas M (m:=m))
  simp_rw [Allocation.queryCost_moment _ _ hr]
  exact h.lintegral_prod_right'.pow_const _

theorem triggered_cost_pow (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (η : Measure U) [IsProbabilityMeasure η] (w : Space d) (hr : 0 < r) :
    queryCost (tapeLaw d μ m η) (p.triggered M w) r ^ r =
      p.chance μ w * (M.forwardCost η r w)^r := by
  have hm : Measurable (fun u => (M.forwardWork w u : ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp (M.measurableWorkAt w)
  have hflag : Measurable (fun y => ENNReal.ofReal (p.flag (w,y))) :=
    p.flag_meas.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun t : Tape d Ω U m =>
      ENNReal.ofReal (p.flag (w,t.1)) * (M.forwardWork w t.2.2 : ℝ≥0∞)^r) :=
    (hflag.comp measurable_fst).mul (hm.comp measurable_snd.snd)
  rw [queryCost_pow _ _ hr,Operations.forwardCost,queryCost_pow _ _ hr]
  simp only [queryMoment,p.triggered_pow M _ _ hr]
  rw [lintegral_prod _ ht.aemeasurable,chance,
    ← lintegral_mul_const _ hflag]
  refine lintegral_congr fun y => ?_
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod _ (show Measurable (fun t : Rest d Ω m × U =>
      (M.forwardWork w t.2 : ℝ≥0∞)^r) from hm.comp measurable_snd).aemeasurable]
  simp

end GaussianTilts.Step.Sensor
