module

public import GaussianTilts.LocalRho

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The explicit 9/4 moment, before restricting the reference trial.
The resulting exponential envelope is summable over all levels. -/

variable {m d i : ℕ} {β : Type*} {δ ξ k : ℝ} {l l₀ : Space d → β → ℝ}
def rhoCap (i : ℕ) := Real.exp (order*(0.004+0.0062*(amp i)^2))
def scoreCap := (2:ℝ)^order * 2 * Real.exp (order*0.004)
def scoreEnvelope (i : ℕ) := scoreCap * Real.exp (-0.004*(amp i)^2)

theorem order_pos : 0 < order := lt_of_lt_of_le zero_lt_one order_ge
theorem rhoCap_ge (i : ℕ) : 1 ≤ rhoCap i :=
  Real.one_le_exp (by have := order_pos; positivity)
theorem scoreCap_pos : 0 < scoreCap := by unfold scoreCap; positivity
theorem scoreEnvelope_pos (i : ℕ) : 0 < scoreEnvelope i := mul_pos scoreCap_pos (Real.exp_pos _)

theorem score_pow_le (hk : 0 < k) (u : Fin m → ℝ) (ε : Signs m) :
    score k u ε ^ order ≤ (2*k)^order * (1+density u ε ^ order) := by
  have hr := density_pos u ε
  rcases le_total (density u ε) 1 with h|h
  · refine (Real.rpow_le_rpow (score_pos hk u ε).le
      (show score k u ε ≤ 2*k from by rw [score]; nlinarith) order_pos.le).trans ?_
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
  · refine (Real.rpow_le_rpow (score_pos hk u ε).le
      (show score k u ε ≤ 2*k*density u ε from by rw [score]; nlinarith) order_pos.le).trans ?_
    rw [Real.mul_rpow (by positivity) hr.le]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem pow_envelope (i : ℕ) :
    (2*coeff i)^order * (1+rhoCap i) ≤ scoreEnvelope i := by
  have hk := coeff_pos i
  refine (mul_le_mul_of_nonneg_left
    (show 1+rhoCap i ≤ 2*rhoCap i from by linarith [rhoCap_ge i])
      (by positivity : 0 ≤ (2*coeff i)^order)).trans ?_
  rw [Real.mul_rpow (by norm_num) hk.le, coeff, ← Real.exp_mul, rhoCap, scoreEnvelope, scoreCap,
    show (2:ℝ)^order * Real.exp (-(amp i)^2/125*order) *
        (2*Real.exp (order*(0.004+0.0062*(amp i)^2))) =
      (2:ℝ)^order * 2 * (Real.exp (-(amp i)^2/125*order) *
        Real.exp (order*(0.004+0.0062*(amp i)^2))) by ring,
    mul_assoc ((2:ℝ)^order * 2) (Real.exp (order*0.004)), ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold order
  linarith [sq_nonneg (amp i)]

theorem score_pow_transport {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → Fin m → ℝ}
    (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r)
    (h : (∫⁻ V, ∫⁻ ε, ENNReal.ofReal (density (u V) ε ^ order) ∂fair m ∂μ) ≤
      ENNReal.ofReal r) :
    (∫⁻ V, ∫⁻ ε, ENNReal.ofReal (score k (u V) ε ^ order) ∂fair m ∂μ) ≤
      ENNReal.ofReal ((2*k)^order * (1+r)) := by
  have hkp : 0 ≤ (2*k)^order := by positivity
  rw [ENNReal.ofReal_mul hkp, ENNReal.ofReal_add zero_le_one hr, ENNReal.ofReal_one]
  refine le_trans ?_ (mul_le_mul_right (add_le_add le_rfl h) _)
  calc
    _ ≤ ∫⁻ V, ∫⁻ ε, ENNReal.ofReal ((2*k)^order) *
        (1+ENNReal.ofReal (density (u V) ε ^ order)) ∂fair m ∂μ := by
      refine lintegral_mono (fun V => lintegral_mono (fun ε => ?_))
      have hs := ENNReal.ofReal_mono (score_pow_le hk (u V) ε)
      rwa [ENNReal.ofReal_mul hkp, ENNReal.ofReal_add zero_le_one
        (Real.rpow_nonneg (density_pos _ _).le _), ENNReal.ofReal_one] at hs
    _ = _ := by
      simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

namespace Regular
variable [MeasurableSpace β] {ν : Measure β} (H : Regular ν l l₀ δ ξ)
include H

theorem rho_order_bound (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d)
    (U : Space d) (v : β) :
    (∫⁻ V, ∫⁻ ε, ENNReal.ofReal
      ((density (signal l δ (halfWidth d i) (bias i) U v V) ε)^order)
      ∂fair (rows i) ∂columnLaw d (rows i)) ≤ ENNReal.ofReal (rhoCap i) := by
  refine (H.rho_observed_bound (rows_pos i) (halfWidth_pos hd i) order_ge
    (exponent_lt i) (bias_pos i).le U v).trans ?_
  apply ENNReal.ofReal_mono
  rw [rhoCap, mul_add, Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (tol_bias hd H.δpos hξ hi) order_pos.le)) (rho_numerical i) (by positivity) (by positivity)

theorem score_order_bound (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d)
    (U : Space d) (v : β) :
    (∫⁻ V, ∫⁻ ε, ENNReal.ofReal
      ((score (coeff i) (signal l δ (halfWidth d i) (bias i) U v V) ε)^order)
      ∂fair (rows i) ∂columnLaw d (rows i)) ≤ ENNReal.ofReal (scoreEnvelope i) :=
  (score_pow_transport (coeff_pos _) (zero_le_one.trans (rhoCap_ge i))
    (H.rho_order_bound hd hξ hi U v)).trans (ENNReal.ofReal_mono (pow_envelope i))

end Regular
end GaussianTilts.Local
