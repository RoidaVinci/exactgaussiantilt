module

public import GaussianTilts.TransportSegment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! The displacement form of the change-of-variables estimate is a statement
about all nonnegative measurable functions. No density version needs to be
chosen jointly in interpolation time. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def correction (t u : ℝ) (x y : E) :=
  ENNReal.ofReal (Real.exp (-t*u + s t * ‖y-x‖^2/2))

def Displacement (μ : Measure E) (u : E → ℝ) (T : E → E) : Prop :=
  ∀ t ∈ timeInterval, ∀ F : E → ℝ≥0∞, Measurable F →
    (∫⁻ x, F (interpolate x (T x) t) * correction t (u (T x)) x (T x) ∂μ) ≤ ∫⁻ z, F z ∂μ

def mixtureEnergy (g u : E → ℝ) (b : ℝ) (z : E) :=
  (1 + Real.exp (b+u z)) * energy g z

def transportedEnergy (g u : E → ℝ) (T : E → E) (L b : ℝ) (x : E) (t : ℝ) :=
  ENNReal.ofReal (pathEnergy g x (T x) L b (u (T x)) t)

variable {μ : Measure E} {g u : E → ℝ} {T : E → E} {L b t : ℝ}

omit [MeasurableSpace E] in
theorem mixtureEnergy_nonneg (g u : E → ℝ) (b : ℝ) (z : E) :
    0 ≤ mixtureEnergy g u b z := mul_nonneg (by positivity) (energy_nonneg _ _)

omit [MeasurableSpace E] in
theorem transportedEnergy_pointwise (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hl : ∀ x y, u y - u x ≤ L*‖y-x‖ + 2) (g : E → ℝ) (T : E → E)
    (ht : t ∈ timeInterval) (x : E) :
    transportedEnergy g u T L b x t ≤ ENNReal.ofReal (envelope L b t) *
      (ENNReal.ofReal (mixtureEnergy g u b (interpolate x (T x) t)) *
        correction t (u (T x)) x (T x)) := by
  let z := interpolate x (T x) t
  have h := hl z (T x)
  rw [distance_remaining x (T x) ht, ← mul_assoc] at h
  have h₁ := dualWeight_le (b := b) (norm_nonneg _) h
  have h₂ := uniform_bound (u := u (T x)) hL hb (norm_nonneg (T x-x)) ht
  rw [correction, ← ENNReal.ofReal_mul (mixtureEnergy_nonneg _ _ _ _),
    ← ENNReal.ofReal_mul (envelope_nonneg hL), transportedEnergy, pathEnergy, mixtureEnergy]
  apply ENNReal.ofReal_mono
  calc
    _ ≤ (envelope L b t * (1 + Real.exp (b+u z)) *
          Real.exp (-t*u (T x) + s t*‖T x-x‖^2/2)) * energy g z := by
        apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
        exact h₁.trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)
    _ = _ := by unfold z; ring

variable [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
theorem mixtureEnergy_measurable (hg : ContDiff ℝ 1 g) (hu : Measurable u) :
    Measurable (mixtureEnergy g u b) := by
  have hm := (energy_continuous hg).measurable
  unfold mixtureEnergy
  fun_prop

theorem transportedEnergy_measurable (hg : ContDiff ℝ 1 g) (hu : Measurable u)
    (hT : Measurable T) : Measurable (Function.uncurry (transportedEnergy g u T L b)) := by
  have hm := (energy_continuous hg).measurable
  unfold Function.uncurry transportedEnergy pathEnergy dualWeight loss shift s interpolate
  fun_prop

omit [SecondCountableTopology E] in
theorem transportedEnergy_at_time (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hl : ∀ x y, u y - u x ≤ L*‖y-x‖ + 2) (hg : ContDiff ℝ 1 g) (hu : Measurable u)
    (hD : Displacement μ u T) (ht : t ∈ timeInterval) :
    (∫⁻ x, transportedEnergy g u T L b x t ∂μ) ≤ ENNReal.ofReal (envelope L b t) *
      ∫⁻ z, ENNReal.ofReal (mixtureEnergy g u b z) ∂μ := by
  refine (lintegral_mono (transportedEnergy_pointwise hL hb hl g T ht)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hD t ht _ (mixtureEnergy_measurable hg hu).ennreal_ofReal) _

theorem transportedEnergy_total [SFinite μ] (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hl : ∀ x y, u y - u x ≤ L*‖y-x‖ + 2) (hg : ContDiff ℝ 1 g)
    (hu : Measurable u) (hT : Measurable T) (hD : Displacement μ u T) :
    (∫⁻ x, ∫⁻ t, transportedEnergy g u T L b x t ∂timeLaw ∂μ) ≤
    ENNReal.ofReal (width L b) * ∫⁻ z, ENNReal.ofReal (mixtureEnergy g u b z) ∂μ := by
  rw [lintegral_lintegral_swap (transportedEnergy_measurable hg hu hT).aemeasurable]
  have hle : ∀ᵐ t ∂timeLaw, (∫⁻ x, transportedEnergy g u T L b x t ∂μ) ≤
      ENNReal.ofReal (envelope L b t) * ∫⁻ z, ENNReal.ofReal (mixtureEnergy g u b z) ∂μ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
      transportedEnergy_at_time hL hb hl hg hu hD ht
  refine (lintegral_mono_ae hle).trans ?_
  have hm : Measurable (envelope L b) := by unfold envelope edge middle; fun_prop
  rw [lintegral_mul_const _ hm.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal
    (envelope_integrable hL) (Eventually.of_forall fun _ => envelope_nonneg hL)]
  exact mul_le_mul_left (ENNReal.ofReal_mono (envelope_integral_le hL)) _

theorem trace_lintegral [SFinite μ] (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hl : ∀ x y, u y - u x ≤ L*‖y-x‖ + 2) (hg : ContDiff ℝ 1 g)
    (hu : Measurable u) (hT : Measurable T) (hD : Displacement μ u T) :
    (∫⁻ x, ENNReal.ofReal ((g (T x)-g x)^2) ∂μ) ≤
      ENNReal.ofReal (traceBound L b) * ∫⁻ z, ENNReal.ofReal (mixtureEnergy g u b z) ∂μ := by
  have hp : 0 < L := by linarith
  have hq := (div_pos (width_positive L b) hp).le
  have hpt (x : E) :
      ENNReal.ofReal ((g (T x)-g x)^2) ≤ ENNReal.ofReal (width L b / L) *
        ∫⁻ t, transportedEnergy g u T L b x t ∂timeLaw := by
    unfold transportedEnergy
    rw [← ofReal_integral_eq_lintegral_ofReal (pathEnergy_integrable hg _ _ _ _ _)
      (Eventually.of_forall fun _ => pathEnergy_nonneg _ _ _ _ _ _ _),
      ← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_mono (segment_trace hL hb hg _ _ _)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (transportedEnergy_total hL hb hl hg hu hT hD)
    (ENNReal.ofReal (width L b / L))).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hq]
  exact mul_le_mul_left (ENNReal.ofReal_mono (widths_product_le hL)) _

/-- Trace estimate with the precise exp(L²/8)/L factor for every map satisfying
the displacement bound. The map does not depend on b. -/
theorem trace_of_displacement [SFinite μ] (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hl : ∀ x y, u y - u x ≤ L*‖y-x‖ + 2) (hg : ContDiff ℝ 1 g)
    (hu : Measurable u) (hT : Measurable T) (hD : Displacement μ u T)
    (he : Integrable (mixtureEnergy g u b) μ) :
    (∫ x, (g (T x)-g x)^2 ∂μ) ≤ traceBound L b * ∫ z, mixtureEnergy g u b z ∂μ := by
  have h := trace_lintegral hL hb hl hg hu hT hD
  rw [← ofReal_integral_eq_lintegral_ofReal he
    (Eventually.of_forall fun _ => mixtureEnergy_nonneg _ _ _ _)] at h
  have hm : Measurable (fun x => (g (T x)-g x)^2) := by
    have := hg.continuous.measurable
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hm.aestronglyMeasurable]
  refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (traceBound_positive hL).le,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => mixtureEnergy_nonneg _ _ _ _))]

end GaussianTilts.Transport
