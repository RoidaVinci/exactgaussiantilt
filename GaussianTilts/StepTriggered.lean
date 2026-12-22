module

public import GaussianTilts.StepTriggeredForward

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Step.Sensor

/-! The selected record has density R relative to the ordinary batch. This
gives the central optional cost by the same mixed norm as the forward trial. -/

open Allocation (Operations queryCost queryCost_pow queryMoment)

variable {d m : ℕ} {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
  (p : Sensor d Ω) {M : Operations (Space d) U V}
  {μ : Measure Ω} {η : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  {r D n : ℝ}

theorem centralTriggered_moment (M : Operations (Space d) U V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (η : Measure U) [IsProbabilityMeasure η] (hr : 0 < r) :
    queryMoment (centralLaw d μ m η) (p.centralTriggered M) r ≤
      ENNReal.ofReal (Real.exp 2) *
        ∫⁻ w, queryCost (tapeLaw d μ m η) (p.triggered M w) r ^ r ∂gaussian d := by
  let c : Batch d Ω m × U → ℕ :=
    {a : Batch d Ω m × U | a.1 none ∈ p.request}.indicator
      (fun a => M.forwardWork (a.1 none).1 a.2)
  let ψ := fun a => (c a : ℝ≥0∞)^r
  have hm : Measurable (fun a : Batch d Ω m × U => a.1 none) :=
    (measurable_pi_apply none).comp measurable_fst
  have hc : Measurable c := (M.measurableForwardWork.comp
    (hm.fst.prodMk measurable_snd)).indicator (p.request_meas.preimage hm)
  have hψ : Measurable ψ := (measurable_of_countable (fun t : ℕ => (t:ℝ≥0∞)^r)).comp hc
  change (∫⁻ z, ψ (p.selected z.1,z.2) ∂centralLaw d μ m η) ≤ _
  rw [p.selected_joint μ hψ]
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal (Real.exp 2) * ψ a ∂joint d μ m η :=
      lintegral_mono fun a => mul_le_mul_left (ENNReal.ofReal_mono (p.R_upper _)) _
    _ = _ := by
      have hu : Measurable (fun a : Space d × Tape d Ω U m => ψ (join a)) :=
        hψ.comp join_meas
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← (join_law d μ m η).lintegral_comp hψ, lintegral_prod _ hu.aemeasurable]
      simp_rw [queryCost_pow _ _ hr]
      rfl

theorem centralTriggered_compare (M : Operations (Space d) U V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (η : Measure U) [IsProbabilityMeasure η] (hr : 1 ≤ r) :
    queryCost (centralLaw d μ m η) (p.centralTriggered M) r ≤
      ENNReal.ofReal (Real.exp 2) *
        eLpNorm (fun w => queryCost (tapeLaw d μ m η) (p.triggered M w) r)
          (ENNReal.ofReal (2*r)) (gaussian d) := by
  have hr' : 0 < r := by linarith
  have h0 : 0 ≤ 1/r := by positivity
  rw [Allocation.queryCost_moment _ _ hr']
  refine (ENNReal.rpow_le_rpow (p.centralTriggered_moment M μ m η hr') h0).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0]
  refine mul_le_mul' ?_ ?_
  · rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le h0]
    exact ENNReal.ofReal_mono (Real.rpow_le_self_of_one_le (Real.one_le_exp (by norm_num))
      ((div_le_one hr').mpr hr))
  · refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_mono (by linarith : r ≤ 2*r)))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr').ne'
      ENNReal.ofReal_ne_top (p.triggered_cost_meas M μ m η hr').aestronglyMeasurable,
      ENNReal.toReal_ofReal hr'.le]
    simp only [eNorm_eq_self,le_refl]

theorem centralTriggered_cost (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hflag : (∫ z, p.flag z ∂law d μ) ≤ lossRate*Real.exp (-n/64)) (hD : 0 ≤ D)
    (h : eLpNorm (M.forwardCost η r) (ENNReal.ofReal (4*r)) (gaussian d) ≤ ENNReal.ofReal D) :
    queryCost (centralLaw d μ m η) (p.centralTriggered M) r ≤
      ENNReal.ofReal (Real.exp 2*(lossRate+1)*Real.exp (-(√n)/(256*r))*D) := by
  refine (p.centralTriggered_compare M μ m η hr).trans ?_
  rw [mul_assoc (Real.exp 2),mul_assoc (Real.exp 2),ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (p.triggered_cost hr hn hflag hD h) _

end GaussianTilts.Step.Sensor
