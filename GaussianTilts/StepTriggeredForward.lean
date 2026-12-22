module

public import GaussianTilts.StepTriggeredWork

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Step.Sensor

/-! A request contributes only its conditional r-th moment. Hölder is applied
on the distinguished candidate, keeping the tape exponent fixed. -/

open Allocation (Operations queryCost)

variable {d m : ℕ} {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
  (p : Sensor d Ω) {M : Operations (Space d) U V}
  {μ : Measure Ω} {η : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  {r D n : ℝ}

theorem chance_integral (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫⁻ w, p.chance μ w ∂gaussian d) =
      ENNReal.ofReal (∫ z, p.flag z ∂law d μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (p.flag_integrable _)
    (Eventually.of_forall p.flag_nonneg),lintegral_prod _ p.flag_meas.ennreal_ofReal.aemeasurable]
  rfl

theorem decay_weaken (hr : 1 ≤ r) (hn : 24 ≤ n) :
    (lossRate*Real.exp (-n/64))^(1/(4*r)) ≤
      (lossRate+1)*Real.exp (-(√n)/(256*r)) := by
  have h0 := lossRate_pos
  have hpr : 0 < r := by linarith
  have hpn : 1 ≤ n := by linarith
  rw [Real.mul_rpow h0.le (Real.exp_pos _).le, ← Real.exp_mul]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · refine (Real.rpow_le_rpow h0.le (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1/(4*r))).trans ?_
    exact Real.rpow_le_self_of_one_le (by linarith)
      ((div_le_one (by positivity)).mpr (by linarith))
  · apply Real.exp_le_exp.mpr
    have hs : √n ≤ n := Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans hpn, le_self_pow₀ hpn (by decide)⟩
    field_simp
    linarith

theorem chance_bound (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hflag : (∫ z, p.flag z ∂law d μ) ≤ lossRate*Real.exp (-n/64)) :
    eLpNorm (p.chance μ) 2 (gaussian d) ^ (1/(2*r)) ≤
      ENNReal.ofReal ((lossRate+1)*Real.exp (-(√n)/(256*r))) := by
  have hle : (∫⁻ w, p.chance μ w ^ (2:ℝ) ∂gaussian d) ≤
      ENNReal.ofReal (lossRate*Real.exp (-n/64)) := by
    refine (lintegral_mono (fun w => ENNReal.rpow_le_self_of_le_one
      (p.chance_le μ w) (by norm_num : (1:ℝ) ≤ 2))).trans ?_
    rw [p.chance_integral μ]
    exact ENNReal.ofReal_mono hflag
  rw [Allocation.norm2_ennreal _ _ (p.chance_meas μ),← ENNReal.rpow_mul,
    show 1/(2:ℝ)*(1/(2*r)) = 1/(4*r) by ring]
  refine (ENNReal.rpow_le_rpow hle (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg lossRate_pos.le (Real.exp_pos _).le)
    (by positivity)]
  exact ENNReal.ofReal_mono (decay_weaken hr hn)

theorem triggered_holder (M : Operations (Space d) U V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (η : Measure U) [IsProbabilityMeasure η] (hr : 0 < r) :
    eLpNorm (fun w => queryCost (tapeLaw d μ m η) (p.triggered M w) r)
      (ENNReal.ofReal (2*r)) (gaussian d) ≤
      eLpNorm (p.chance μ) 2 (gaussian d) ^ (1/(2*r)) *
      eLpNorm (M.forwardCost η r) (ENNReal.ofReal (4*r)) (gaussian d) := by
  have h := Allocation.weighted_hoelder (gaussian d) (p.chance_meas μ)
    (M.forwardCost_measurable η hr) (by positivity : 0 < 2*r)
  rw [show 2*(2*r) = 4*r by ring] at h
  refine le_trans ?_ h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top (p.triggered_cost_meas M μ m η hr).aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity)]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun w => ?_) (by positivity)
  simp only [eNorm_eq_self]
  rw [mul_comm (2:ℝ) r, ENNReal.rpow_mul, p.triggered_cost_pow _ _ _ _ _ hr,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.rpow_mul]
  exact mul_le_mul_left (ENNReal.rpow_le_self_of_le_one (p.chance_le μ _) (by norm_num)) _

theorem triggered_cost (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hflag : (∫ z, p.flag z ∂law d μ) ≤ lossRate*Real.exp (-n/64)) (hD : 0 ≤ D)
    (h : eLpNorm (M.forwardCost η r) (ENNReal.ofReal (4*r)) (gaussian d) ≤ ENNReal.ofReal D) :
    eLpNorm (fun w => queryCost (tapeLaw d μ m η) (p.triggered M w) r)
      (ENNReal.ofReal (2*r)) (gaussian d) ≤
      ENNReal.ofReal ((lossRate+1)*Real.exp (-(√n)/(256*r))*D) := by
  rw [ENNReal.ofReal_mul' hD]
  exact (p.triggered_holder M μ m η (by linarith : 0 < r)).trans
    (mul_le_mul' (p.chance_bound hr hn hflag) h)

end GaussianTilts.Step.Sensor
