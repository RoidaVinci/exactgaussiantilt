module

public import GaussianTilts.FixedSpec
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

open Real Filter Topology
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Fixed

open Paper

theorem log_nat_top : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem sqrt_log_top : Tendsto (fun d : ℕ => √(Real.log d)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp log_nat_top

/-- Any fixed positive power dominates a constant times log d. -/
theorem log_small {s : ℝ} (hs : 0 < s) (A : ℝ) :
    ∀ᶠ d : ℕ in atTop, A * Real.log d ≤ (d:ℝ)^s := by
  have ht := (Real.tendsto_exp_div_pow_atTop 1).comp (log_nat_top.const_mul_atTop hs)
  filter_upwards [ht.eventually (eventually_ge_atTop (A/s)),
    log_nat_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with d h hd hd'
  change A/s ≤ Real.exp (s * Real.log d) / (s * Real.log d)^1 at h
  rw [pow_one,le_div_iff₀ (by positivity)] at h
  rw [Real.rpow_def_of_pos (by positivity),mul_comm (Real.log d)]
  convert h using 1
  field_simp

theorem linear_of_order (order : DimensionOrderClaim) : LinearBudgetClaim := by
  intro ε c he he' hc
  obtain ⟨a,b,ha,hb,h⟩ := order ε c he he' hc
  constructor
  · rintro ⟨C,hC,hupper⟩
    by_contra! hn
    obtain ⟨d,hd,hbnd,hCu,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (h.and (hupper.and (sqrt_log_top.eventually (eventually_gt_atTop (C/a)))))).exists
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hbig : (d:ℝ) ≤ (d:ℝ)^(c/8) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hd' (by linarith : (1:ℝ) ≤ c/8)
    have hstrict : C*(d:ℝ) < a*√(Real.log d)*(d:ℝ)^(c/8) :=
      (mul_lt_mul_of_pos_right (by linarith [(div_lt_iff₀ ha).mp hs] : C < a*√(Real.log d))
        (by positivity : (0:ℝ) < d)).trans_le (mul_le_mul_of_nonneg_left hbig (by positivity))
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbnd.1.trans hCu)
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hle
    exact hstrict.not_ge hle
  · intro hlt
    refine ⟨b,hb,?_⟩
    filter_upwards [h,log_small (show 0 < 1-c/8 by linarith) 1,
      log_nat_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with d hd hs hl hd'
    apply hd.2.trans
    apply ENNReal.ofReal_le_ofReal
    have hsq : √(Real.log d) ≤ Real.log d := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith,by nlinarith⟩
    rw [one_mul] at hs
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb.le
    refine (mul_le_mul_of_nonneg_right (hsq.trans hs) (by positivity : 0 ≤ (d:ℝ)^(c/8))).trans ?_
    rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]

end GaussianTilts.Fixed
