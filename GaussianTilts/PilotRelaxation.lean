module

public import GaussianTilts.PilotLabel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Exponential relaxation near a successful bracket. All numerical
constants in the rate are independent of dimension and oracle tolerance. -/

open Transport
variable {d : ℕ} {L ξ a A : ℝ} {f v : Space d → ℝ}

def mixTime (L A : ℝ) := (1 + gapConstant A) * scale (L^2)

theorem scale_one_le (L : ℝ) : 1 ≤ scale (L^2) :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (Real.one_le_exp (by positivity))

theorem mixTime_pos (L A : ℝ) : 0 < mixTime L A :=
  mul_pos (add_pos zero_lt_one (gapConstant_positive _)) (scale_pos _)

theorem gapScale_le (hL : 1 ≤ L) : gapScale L * L^2 ≤ scale (L^2) := by
  have h : 0 < L := by linarith
  rw [scale_sq h.le, gapScale, show Real.exp (L^2/8) / L * L^2 =
    L * Real.exp (L^2/8) from by field_simp]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le

theorem prior_gap (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (ha : logZ f - a ≤ A) (hv : BM v)
    (hc : (∫ x, v x ∂prior f a) = 0) (hg : ContDiff ℝ 1 v) (hb : testBound v) :
    second (prior f a) v ≤ gapConstant A * gapScale L * dirichlet (prior f a) v := by
  have := mixture_probability hf.probability (logZ f-a)
  have h := mixture_poincare hL hξ hf hA ha hg hb
  rw [hv.variance, mixture, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  unfold prior at hc
  rw [hc, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_left_comm
    (gapConstant A * gapScale L)] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem relax_scalar {C S x y : ℝ} (hC : 0 < C) (hS : 1 ≤ S)
    (hx : 0 ≤ x) (h : y ≤ C*S*(x-y)) :
    y ≤ Real.exp (-1 / ((1+C)*S)) * x := by
  have hSp : 0 < S := by linarith
  have hp : 0 < 1+C*S := by positivity
  have hq : 0 < (1+C)*S := by positivity
  calc
    y ≤ (-1/(1+C*S) + 1) * x := by
      field_simp
      linarith
    _ ≤ (-1/((1+C)*S) + 1) * x := by
      refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) hx
      rw [div_le_div_iff₀ hp hq]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx

theorem step_relaxation (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (ha : logZ f - a ≤ A) (hv : BM v)
    (hc : (∫ x, v x ∂prior f a) = 0) :
    second (prior f a) (step f L a v) ≤
      Real.exp (-1 / mixTime L A) * second (prior f a) v := by
  have hu := hv.posterior hL hf a
  have hs := prior_gap hL hξ hf hA ha (hv.step hL hf a)
    ((stationary hL hf a hv).trans hc) (noise_contDiff hu _) (noise_testBound hu _)
  refine relax_scalar (gapConstant_positive _) (scale_one_le L) (second_nonneg _ _) (hs.trans ?_)
  refine (mul_le_mul_of_nonneg_left (step_dissipation hL hf a hv)
    (mul_pos (gapConstant_positive _) (gapScale_positive hL)).le).trans ?_
  rw [← mul_assoc, mul_assoc (gapConstant A)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gapScale_le hL) (gapConstant_positive _).le)
    (sub_nonneg.mpr (contraction hL hf a hv))

theorem walk_relaxation (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (ha : logZ f - a ≤ A) (hv : BM v)
    (hc : (∫ x, v x ∂prior f a) = 0) (n : ℕ) :
    second (prior f a) (walk f L a v n) ≤
      Real.exp (-(n:ℝ) / mixTime L A) * second (prior f a) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ]
    refine (step_relaxation hL hξ hf hA ha (hv.walk hL hf a n)
      ((walk_stationary hL hf a hv n).trans hc)).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
    congr 2
    ring

theorem label_refined (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (ha : logZ f - a ≤ A) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 2 * mixTime L A * Real.log (1/δ) ≤ (n:ℝ)) :
    |labelProbability f L a n - fraction (logZ f-a)| ≤ δ := by
  rw [abs_sub_comm]
  apply (sq_le_sq₀ (abs_nonneg _) hδ.le).mp
  rw [sq_abs]
  refine (label_sq_le_second hL hf _ _).trans ?_
  refine (walk_relaxation hL hξ hf hA ha (signal_bm hf.1 a)
    (signal_centered hf a) n).trans ?_
  refine (mul_le_of_le_one_right (Real.exp_pos _).le
    ((signal_second hf a).trans (fraction_lt_one _).le)).trans ?_
  rw [← Real.exp_log hδ, ← Real.exp_natCast_mul, Real.exp_le_exp,
    div_le_iff₀ (mixTime_pos _ _)]
  rw [one_div, Real.log_inv] at hn
  norm_num
  linarith

end GaussianTilts.Pilot
