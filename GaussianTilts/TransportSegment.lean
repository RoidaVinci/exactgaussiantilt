module

public import GaussianTilts.TransportScale

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Deterministic trace along one segment. The weighted Cauchy--Schwarz step is
proved by integrating a quadratic inequality, including zero-length segments. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L b : ℝ} {g : E → ℝ}

def interpolate (x y : E) (t : ℝ) := (1-t) • x + t • y

@[simp] theorem interpolate_zero (x y : E) : interpolate x y 0 = x := by
  simp [interpolate]

@[simp] theorem interpolate_one (x y : E) : interpolate x y 1 = y := by
  simp [interpolate]

theorem interpolate_deriv (x y : E) (t : ℝ) :
    HasDerivAt (interpolate x y) (y-x) t := by
  rw [sub_eq_add_neg, add_comm]
  unfold interpolate
  simpa only [neg_one_smul, one_smul, Pi.add_def] using
    (((hasDerivAt_id' t).const_sub 1).smul_const x).add
      ((hasDerivAt_id' t).smul_const y)

theorem distance_remaining (x y : E) {t : ℝ} (ht : t ∈ timeInterval) :
    ‖y - interpolate x y t‖ = (1-t) * ‖y-x‖ := by
  rw [show y - interpolate x y t = (1-t) • (y-x) from by unfold interpolate; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]

def energy (g : E → ℝ) (x : E) := ‖fderiv ℝ g x‖^2

theorem energy_continuous (hg : ContDiff ℝ 1 g) : Continuous (energy g) :=
  (hg.continuous_fderiv one_ne_zero).norm.pow 2

theorem energy_nonneg (g : E → ℝ) (x : E) : 0 ≤ energy g x := sq_nonneg _

def slope (g : E → ℝ) (x y : E) (t : ℝ) :=
  fderiv ℝ g (interpolate x y t) (y-x)

theorem slope_continuous (hg : ContDiff ℝ 1 g) (x y : E) : Continuous (slope g x y) :=
  ((hg.continuous_fderiv one_ne_zero).comp
    (show Continuous (interpolate x y) by unfold interpolate; fun_prop)).clm_apply continuous_const

theorem slope_integral (hg : ContDiff ℝ 1 g) (x y : E) :
    (∫ t, slope g x y t ∂timeLaw) = g y - g x := by
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (g ∘ interpolate x y) (slope g x y t) t :=
    fun t _ => ((hg.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt _
      (interpolate_deriv x y t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((slope_continuous hg x y).intervalIntegrable 0 1)
  simpa [timeLaw, timeInterval, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] using he

def pathEnergy (g : E → ℝ) (x y : E) (L b u t : ℝ) :=
  dualWeight L b ‖y-x‖ u t * energy g (interpolate x y t)

theorem pathEnergy_nonneg (g : E → ℝ) (x y : E) (L b u t : ℝ) :
    0 ≤ pathEnergy g x y L b u t :=
  mul_nonneg (dualWeight_nonneg (norm_nonneg _)) (energy_nonneg _ _)

theorem pathEnergy_integrable (hg : ContDiff ℝ 1 g) (x y : E) (L b u : ℝ) :
    Integrable (pathEnergy g x y L b u) timeLaw := by
  have hc : Continuous (pathEnergy g x y L b u) := by
    refine Continuous.mul ?_ ((energy_continuous hg).comp ?_)
    · unfold dualWeight loss s shift
      fun_prop
    · unfold interpolate
      fun_prop
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem weighted_quadratic {f w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hf : f^2 ≤ w*v)
    (a : ℝ) : 2*a*f ≤ a^2*w + v := by
  rcases hw.eq_or_lt with he|hp
  · subst w
    have h : f = 0 := by nlinarith
    simp [h, hv]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (a*w-f)]

theorem weighted_cauchy {D d v : ℝ} (hD : 0 < D)
    (h : ∀ a, 2*a*d ≤ a^2*D + v) : d^2 ≤ D*v := by
  have hi := h (d/D)
  field_simp at hi
  linarith

theorem segment_trace (hL : 1 ≤ L) (hb : 0 ≤ b) (hg : ContDiff ℝ 1 g)
    (x y : E) (u : ℝ) :
    (g y - g x)^2 ≤ width L b / L * ∫ t, pathEnergy g x y L b u t ∂timeLaw := by
  have hp : 0 < L := by linarith
  apply weighted_cauchy (div_pos (width_positive L b) hp)
  intro a
  let w := weight L b ‖y-x‖ u
  let v := pathEnergy g x y L b u
  have hi : Integrable (slope g x y) timeLaw :=
    (slope_continuous hg x y).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hw : Integrable w timeLaw := weight_integrable _ _ _ _
  have hv : Integrable v timeLaw := pathEnergy_integrable hg _ _ _ _ _
  have he : ∀ t, 2*a*slope g x y t ≤ a^2*w t + v t := by
    intro t
    apply weighted_quadratic (weight_nonneg (norm_nonneg _)) (pathEnergy_nonneg _ _ _ _ _ _ _)
    unfold pathEnergy
    rw [← mul_assoc, weight_mul_dual, energy, mul_comm, ← mul_pow, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ g _).le_opNorm _) _
  have hI := integral_mono (hi.const_mul (2*a)) ((hw.const_mul (a^2)).add hv) he
  simp only [Pi.add_apply] at hI
  rw [integral_const_mul, slope_integral hg, integral_add (hw.const_mul (a^2)) hv,
    integral_const_mul] at hI
  exact hI.trans (add_le_add (mul_le_mul_of_nonneg_left
    (weight_integral_le hL hb (norm_nonneg _)) (sq_nonneg _)) le_rfl)

end GaussianTilts.Transport
