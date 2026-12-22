module

public import GaussianTilts.TransportTriangular

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Application to the normalized tilt, the unnormalized mixture and its
probability normalization. -/

variable {d : ℕ} {L b ξ : ℝ} {f g : Space d → ℝ}

def centered (f : Space d → ℝ) (x : Space d) := f x - logZ f

def nu (f : Space d → ℝ) (b : ℝ) : Measure (Space d) :=
  gaussian d + ENNReal.ofReal (Real.exp b) • target f

def mixture (f : Space d → ℝ) (b : ℝ) : Measure (Space d) :=
  ENNReal.ofReal (1 / (1 + Real.exp b)) • nu f b

def testBound (g : Space d → ℝ) : Prop :=
  ∃ K : ℝ, ∀ x, |g x| ≤ K ∧ ‖fderiv ℝ g x‖ ≤ K

theorem mixture_probability (hf : IsProbabilityMeasure (target f)) (b : ℝ) :
    IsProbabilityMeasure (mixture f b) := by
  have h : 0 < 1 + Real.exp b := by positivity
  constructor
  rw [mixture, nu, smul_apply, add_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos b).le,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ h.ne', ENNReal.ofReal_one]

theorem nu_integral {G : Space d → ℝ} (h₁ : Integrable G (gaussian d))
    (h₂ : Integrable G (target f)) (b : ℝ) :
    (∫ x, G x ∂nu f b) = (∫ x, G x ∂gaussian d) + Real.exp b * ∫ x, G x ∂target f := by
  rw [nu, integral_add_measure h₁ (h₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem mixture_integral {G : Space d → ℝ} (h₁ : Integrable G (gaussian d))
    (h₂ : Integrable G (target f)) (b : ℝ) :
    (∫ x, G x ∂mixture f b) =
      ((∫ x, G x ∂gaussian d) + Real.exp b * ∫ x, G x ∂target f) / (1 + Real.exp b) := by
  rw [mixture, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    nu_integral h₁ h₂]
  ring

theorem target_eq_reweight (hi : Integrable (fun x => Real.exp (f x)) (gaussian d)) :
    target f = reweight (gaussian d) (centered f) := by
  rw [target, Measure.tilted, reweight]
  congr 1
  funext x
  rw [Function.comp_apply, density, centered, Real.exp_sub, logZ, Real.exp_log (integral_exp_pos hi)]

theorem centered_normalized (hf : IsObserved (L^2) ξ f) :
    Normalized (gaussian d) (centered f) := by
  refine ⟨hf.1.sub_const _, ?_⟩
  have := hf.probability
  have h := measure_univ (μ := target f)
  rw [target_eq_reweight hf.integrable_exp, reweight, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact h

theorem centered_oscillation (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f) :
    Oscillation L (centered f) := by
  have hp : 0 ≤ L := by linarith
  obtain ⟨_,f₀,h₀,hclose⟩ := hf
  rw [Real.sqrt_sq hp] at h₀
  intro x y
  have h := LipschitzWith.dist_le_mul h₀ y x
  rw [Real.dist_eq, Real.coe_toNNReal _ hp, dist_eq_norm] at h
  unfold centered
  linarith [(abs_le.mp h).2, (abs_le.mp (hclose y)).2, (abs_le.mp (hclose x)).1]

theorem nu_as_density (hf : IsObserved (L^2) ξ f) (b : ℝ) :
    nu f b = (gaussian d).withDensity
      (fun x => ENNReal.ofReal (1 + Real.exp (b + centered f x))) := by
  have hm := density_measurable.comp (centered_normalized hf).measurable
  rw [nu, target_eq_reweight hf.integrable_exp, reweight, ← withDensity_smul _ hm]
  calc
    _ = (gaussian d).withDensity (1 + ENNReal.ofReal (Real.exp b) • (density ∘ centered f)) := by
      rw [withDensity_add_left (show Measurable (1 : Space d → ℝ≥0∞) from measurable_const),
        withDensity_one]
    _ = _ := by
      congr 1
      funext x
      rw [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, density,
        ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem nu_energy_eq (hf : IsObserved (L^2) ξ f) (b : ℝ) (g : Space d → ℝ) :
    (∫ x, energy g x ∂nu f b) = ∫ x, mixtureEnergy g (centered f) b x ∂gaussian d := by
  have hm : Measurable (fun x => ENNReal.ofReal (1 + Real.exp (b + centered f x))) := by
    have := (centered_normalized hf).measurable
    fun_prop
  rw [nu_as_density hf, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (show 0 ≤ 1 + Real.exp (b + centered f x) by positivity),
    smul_eq_mul, mixtureEnergy]

theorem energy_integrable (hg : ContDiff ℝ 1 g) (hb : testBound g)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] : Integrable (energy g) μ := by
  obtain ⟨K,hK⟩ := hb
  refine (integrable_const (K^2)).mono' (energy_continuous hg).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _ _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hK x).2 2

theorem mixtureEnergy_integrable (hf : IsObserved (L^2) ξ f) (hg : ContDiff ℝ 1 g)
    (hb : testBound g) (b : ℝ) : Integrable (mixtureEnergy g (centered f) b) (gaussian d) := by
  obtain ⟨K,hK⟩ := hb
  have hu := centered_normalized hf
  have hi : Integrable (fun x => 1 + Real.exp (b+centered f x)) (gaussian d) := by
    simp_rw [Real.exp_add]
    exact (integrable_const _).add (hu.integrable.const_mul _)
  refine (hi.mul_const (K^2)).mono' (mixtureEnergy_measurable hg hu.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mixtureEnergy_nonneg _ _ _ _), mixtureEnergy]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hK x).2 2) (by positivity)

/-- Theorem 12, trace assertion. The coupling is common to all offsets and all test
functions. C¹ suffices in place of smoothness. -/
theorem trace_theorem (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f) :
    ∃ T : Space d → Space d, Measurable T ∧ (gaussian d).map T = target f ∧
      ∀ b : ℝ, 0 ≤ b → ∀ g : Space d → ℝ, ContDiff ℝ 1 g → testBound g →
        (∫ x, (g (T x)-g x)^2 ∂gaussian d) ≤
          traceBound L b * ∫ x, ‖fderiv ℝ g x‖^2 ∂nu f b := by
  have hn := centered_normalized hf
  have ho := centered_oscillation hL hξ hf
  obtain ⟨T,hT,hmap,hD⟩ := exists_triangular hn ho
  refine ⟨T,hT,hmap.trans (target_eq_reweight hf.integrable_exp).symm, ?_⟩
  intro b hb g hg hbound
  change _ ≤ traceBound L b * ∫ x, energy g x ∂nu f b
  rw [nu_energy_eq hf]
  exact trace_of_displacement hL hb ho hg hn.measurable hT hD
    (mixtureEnergy_integrable hf hg hbound b)

end GaussianTilts.Transport
