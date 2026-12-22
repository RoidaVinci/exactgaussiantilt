module
public import GaussianTilts.BalancedTargetWork

@[expose] public section

/-! A pair-variance identity and simple tangent inequalities for the logarithmic reward. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 500000

theorem filter₁ : filterConstant 1.36 1 ≤ 0.7 := by
  norm_num only [filterConstant,Nat.cast_one,div_one,pow_one,← exp_add]
  apply exp_reduce (y := 0.9778) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem filter₂ : filterConstant 1.36 2 ≤ 0.475 := by
  have he : filterConstant 1.36 2 = exp 0.64 / 4 := by
    unfold filterConstant
    rw [Nat.cast_ofNat,div_pow,sq (exp 1),← exp_add,← mul_div_assoc,← exp_add]
    norm_num
  rw [he,div_le_iff₀ (by norm_num)]
  apply exp_reduce (y := 1.0409) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem anchor_exp : exp (1.36-8) ≤ 0.00131 := by
  apply exp_reduce (y := 0.66035) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem shifted_linear {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    T*reward 1.36 T s ≤ 7*T + 0.00131*s := by
  unfold reward
  rcases le_total (1.36+log (s/T)) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    positivity
  rw [max_eq_left h]
  have he : T*exp (1.36+log (s/T)-8) ≤ 0.00131*s := by
    rw [show 1.36+log (s/T)-8 = (1.36-8)+log (s/T) by ring,exp_add,exp_log (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right anchor_exp hs.le)
    exact le_of_eq (by field_simp)
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (1.36+log (s/T)-8)) hT.le
  linarith

theorem shifted_square {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    T*(reward 1.36 T s - 4)^2 ≤ 16*T + 0.00524*s := by
  let y := reward 1.36 T s
  change T*(y-4)^2 ≤ _
  rcases le_total y 8 with h|h
  · have hy : 0 ≤ y := le_max_right _ _
    have hh : (y-4)^2 ≤ 16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh hT.le]
  have he : T*exp (y-8) ≤ 0.00131*s := by
    have hy : y = 1.36+log (s/T) := by
      unfold y reward at h ⊢
      apply max_eq_left
      by_contra! hh
      rw [max_eq_right hh.le] at h
      norm_num at h
    rw [hy,show 1.36+log (s/T)-8 = (1.36-8)+log (s/T) by ring,exp_add,
      exp_log (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right anchor_exp hs.le)
    exact le_of_eq (by field_simp)
  have hp : (y-4)^2 ≤ 16 + 4*exp (y-8) := by
    nlinarith [quadratic_le_exp_of_nonneg (sub_nonneg.mpr h),sq_nonneg (y-10)]
  linarith [mul_le_mul_of_nonneg_left hp hT.le]

theorem affine₁ {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    s * markFilter 1.36 T 0 1 s ≤ 4.9*T + 0.000917*s := by
  rw [markFilter,sub_zero,pow_one,← mul_assoc,← mul_assoc,show s * (T/s) = T by field_simp]
  have hh := shifted_linear hT hs
  have hn : 0 ≤ reward 1.36 T s := le_max_right _ _
  have he := mul_le_mul_of_nonneg_right filter₁ (mul_nonneg hT.le hn)
  linarith

theorem affine₂ {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    (T*filterConstant 1.36 2)*(reward 1.36 T s-4)^2 ≤ 7.6*T + 0.002489*s := by
  have h := shifted_square hT hs
  have he := mul_le_mul_of_nonneg_right filter₂ (mul_nonneg hT.le
    (sq_nonneg (reward 1.36 T s-4)))
  linarith

section Variance

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {Y : X → ℝ}

theorem square_integrable (hY : Measurable Y)
    (h₂ : Integrable (fun x => (Y x)^2) μ) : Integrable Y μ := by
  refine ((integrable_const (1:ℝ)).add h₂).mono' hY.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,Pi.add_apply]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Y x+1)],by nlinarith [sq_nonneg (Y x-1)]⟩

theorem variance_pair (hY : Measurable Y) (h₂ : Integrable (fun x => (Y x)^2) μ)
    {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (c/2*(Y x-Y y)^2) ∂μ ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (c*(Y x)^2) ∂μ := by
  have h₁ := square_integrable hY h₂
  let m := ∫ x, Y x ∂μ
  let Q := ∫ x, (Y x)^2 ∂μ
  let U := fun x => (Y x)^2 - 2 * Y x * m + Q
  have hx (x) : Integrable (fun y => (Y x-Y y)^2) μ := by
    simp only [sub_sq]
    exact ((integrable_const _).sub' (h₁.const_mul _)).add h₂
  have he (x) : (∫ y, (Y x-Y y)^2 ∂μ) = U x := by
    simp only [sub_sq]
    rw [integral_add ((integrable_const _).sub' (h₁.const_mul _)) h₂,
      integral_sub (integrable_const _) (h₁.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul]
  have hu : Integrable U μ :=
    (h₂.sub' ((h₁.const_mul 2).mul_const m)).add (integrable_const Q)
  have hp (x) : (∫⁻ y, ENNReal.ofReal (c/2*(Y x-Y y)^2) ∂μ) =
      ENNReal.ofReal (c/2*U x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hx x).const_mul _)
      (Eventually.of_forall fun _ => by positivity),integral_const_mul,he]
  have hn (x) : 0 ≤ U x := by
    rw [← he]
    exact integral_nonneg fun _ => sq_nonneg _
  simp_rw [hp]
  rw [← ofReal_integral_eq_lintegral_ofReal (hu.const_mul _)
      (Eventually.of_forall fun x => mul_nonneg (by positivity) (hn x)),
    ← ofReal_integral_eq_lintegral_ofReal (h₂.const_mul _)
      (Eventually.of_forall fun _ => by positivity),integral_const_mul,integral_const_mul]
  apply ENNReal.ofReal_mono
  have hz : (∫ x, U x ∂μ) = Q - 2*m^2 + Q := by
    unfold U
    rw [integral_add (h₂.sub' ((h₁.const_mul 2).mul_const m)) (integrable_const _),
      integral_sub h₂ ((h₁.const_mul 2).mul_const m),integral_mul_const,
      integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold Q m
    ring
  rw [hz]
  change _ ≤ c*Q
  linarith [mul_nonneg hc (sq_nonneg m)]

end Variance

end GaussianTilts.Paper.Balanced.Wrapper
