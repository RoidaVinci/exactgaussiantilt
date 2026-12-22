module
public import GaussianTilts.BalancedRational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! Polynomial supersolutions of the logistic equation for tanh. -/

open Real MeasureTheory Set
noncomputable section
namespace GaussianTilts.Paper.Balanced.Rational

theorem riccati {R D : ℝ → ℝ} (h : ∀ x, HasDerivAt R (D x) x)
    (h0 : R 0 = 0) (he : ∀ x, 0 ≤ D x + R x ^2 - 1)
    {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ R x := by
  let U := fun y => ∫ u in (0:ℝ)..y, R u
  have hR : Continuous R := continuous_iff_continuousAt.mpr (fun z => (h z).continuousAt)
  have hU (y : ℝ) : HasDerivAt U (R y) y :=
    intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable _ _)
      hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
  have hm : Monotone fun y => (R y * cosh y - sinh y) * exp (U y) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y =>
      (D y + R y ^2 - 1) * cosh y * exp (U y))
    · intro y
      convert (((h y).mul (Real.hasDerivAt_cosh y)).sub
        (Real.hasDerivAt_sinh y)).mul (hU y).exp using 1
      simp only [Pi.sub_apply,Pi.mul_apply]
      ring
    · intro y
      exact mul_nonneg (mul_nonneg (he y) (cosh_pos y).le) (exp_pos _).le
  have hb := hm hx
  simp only [h0,zero_mul,sinh_zero,sub_zero] at hb
  rw [tanh_eq_sinh_div_cosh,div_le_iff₀ (cosh_pos _)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hb (exp_pos _))

set_option maxHeartbeats 3500000 in
theorem deriv_rOdd (x : ℝ) : HasDerivAt rOdd (dOdd x) x := by
  have hx := hasDerivAt_id' x
  have h0 : 0 < 1 + 0.039165*x^2 := by positivity
  have a0 := (hasDerivAt_const (x := x) 0.122714).div
    (((hx.pow 2).const_mul 0.039165).const_add 1) h0.ne'
  have h1 : 0 < 1 + 0.405278*x^2 := by positivity
  have a1 := (hasDerivAt_const (x := x) 0.810621).div
    (((hx.pow 2).const_mul 0.405278).const_add 1) h1.ne'
  unfold rOdd dOdd
  convert hx.mul (((hasDerivAt_const (x := x) 0.066667).add a0).add a1) using 1
  simp only [Pi.pow_apply,Pi.add_apply,Pi.div_apply,mul_one]
  field_simp
  ring

set_option maxHeartbeats 3500000 in
theorem deriv_rEven (x : ℝ) : HasDerivAt rEven (dEven x) x := by
  have hx := hasDerivAt_id' x
  have h0 : 0 < 1 + 0.043593*x^2 := by positivity
  have a0 := (hasDerivAt_const (x := x) 0.125149).div
    ((((hx.pow 2).const_mul 0.043593).const_add 1).pow 2) (pow_ne_zero _ h0.ne')
  have h1 : 0 < 1 + 0.162664*x^2 := by positivity
  have a1 := (hasDerivAt_const (x := x) 0.130156).div
    ((((hx.pow 2).const_mul 0.162664).const_add 1).pow 2) (pow_ne_zero _ h1.ne')
  have h2 : 0 < 1 + 0.290318*x^2 := by positivity
  have a2 := (hasDerivAt_const (x := x) 0.116903).div
    ((((hx.pow 2).const_mul 0.290318).const_add 1).pow 2) (pow_ne_zero _ h2.ne')
  have h3 : 0 < 1 + 0.381578*x^2 := by positivity
  have a3 := (hasDerivAt_const (x := x) 0.059666).div
    ((((hx.pow 2).const_mul 0.381578).const_add 1).pow 2) (pow_ne_zero _ h3.ne')
  unfold rEven dEven
  convert (hx.const_mul 2).mul (((((hasDerivAt_const (x := x) 0.068129).add a0).add a1).add a2).add a3) using 1
  simp only [Pi.pow_apply,Pi.add_apply,Pi.div_apply,mul_one]
  field_simp
  ring

set_option maxHeartbeats 3500000 in
theorem deriv_upper (x : ℝ) : HasDerivAt upper (rEven x) x := by
  have hx := hasDerivAt_id' x
  have h0 : 0 < 1 + 0.043593*x^2 := by positivity
  have a0 := (hasDerivAt_const (x := x) 0.125149).div
    (((hx.pow 2).const_mul 0.043593).const_add 1) h0.ne'
  have h1 : 0 < 1 + 0.162664*x^2 := by positivity
  have a1 := (hasDerivAt_const (x := x) 0.130156).div
    (((hx.pow 2).const_mul 0.162664).const_add 1) h1.ne'
  have h2 : 0 < 1 + 0.290318*x^2 := by positivity
  have a2 := (hasDerivAt_const (x := x) 0.116903).div
    (((hx.pow 2).const_mul 0.290318).const_add 1) h2.ne'
  have h3 : 0 < 1 + 0.381578*x^2 := by positivity
  have a3 := (hasDerivAt_const (x := x) 0.059666).div
    (((hx.pow 2).const_mul 0.381578).const_add 1) h3.ne'
  unfold upper rEven
  convert (hx.pow 2).mul (((((hasDerivAt_const (x := x) 0.068129).add a0).add a1).add a2).add a3) using 1
  simp only [Pi.pow_apply,Pi.add_apply,Pi.div_apply,mul_one]
  field_simp
  ring

theorem tanh_le {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ rOdd x :=
  riccati deriv_rOdd (by simp [rOdd]) odd_eq hx

theorem log_le_right {x : ℝ} (hx : 0 ≤ x) : log (cosh x) ≤ upper x := by
  have h (y : ℝ) : HasDerivAt (fun z => upper z - log (cosh z)) (rEven y - tanh y) y := by
    rw [tanh_eq_sinh_div_cosh]
    exact (deriv_upper y).sub ((Real.hasDerivAt_cosh y).log (cosh_pos y).ne')
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (f := fun y => upper y - log (cosh y)) (f' := fun y => rEven y - tanh y)
    (fun y _ => (h y).continuousAt.continuousWithinAt)
    (fun y _ => (h y).hasDerivWithinAt)
    (fun _ hy => sub_nonneg.mpr (riccati deriv_rEven (by simp [rEven]) even_eq
      (interior_subset hy)))
  have hb := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  simpa [upper] using hb

theorem log_le (x : ℝ) : log (cosh x) ≤ upper x := by
  rcases le_total 0 x with h|h
  · exact log_le_right h
  · simpa [upper] using log_le_right (neg_nonneg.mpr h)

end GaussianTilts.Paper.Balanced.Rational
