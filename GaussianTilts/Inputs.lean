module

public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {d : ℕ} {L B ξ : ℝ} {f g : Space d → ℝ}

theorem IsInput.measurable (h : IsInput L f) : Measurable f :=
  LipschitzWith.continuous h |>.measurable

theorem IsInput.mono (h : IsInput L f) {M : ℝ} (hLM : L ≤ M) : IsInput M f :=
  LipschitzWith.weaken h (Real.toNNReal_mono hLM)

theorem IsInput.observed (h : IsInput L f) (hB : L ^ 2 ≤ B) (hξ : 0 ≤ ξ) :
    IsObserved B ξ f := by
  refine ⟨h.measurable, f, h.mono ?_, by simpa⟩
  exact (le_abs_self _).trans (Real.abs_le_sqrt hB)

private theorem linear_le_quadratic (a t C : ℝ) (hC : 0 < C) :
    a * t ≤ a^2 / (4*C) + C * t^2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4*C)]
  nlinarith [sq_nonneg (2*C*t-a)]

/-- Fernique integrability absorbs any linear Lipschitz growth and bounded error. -/
theorem IsObserved.integrable_exp (h : IsObserved B ξ f) :
    Integrable (fun x => Real.exp (f x)) (gaussian d) := by
  obtain ⟨hf, f₀, h₀, hclose⟩ := h
  obtain ⟨C,hC,hI⟩ := IsGaussian.exists_integrable_exp_sq (gaussian d)
  let a : ℝ := (Real.sqrt B).toNNReal
  refine (hI.const_mul (Real.exp (ξ + f₀ 0 + a^2 / (4*C)))).mono'
    hf.exp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have hdist : |f₀ x - f₀ 0| ≤ a * ‖x‖ := by
    simpa [a, Real.dist_eq] using LipschitzWith.dist_le_mul h₀ x 0
  linarith [(abs_le.mp (hclose x)).2, (abs_le.mp hdist).2, linear_le_quadratic a ‖x‖ C hC]

theorem IsInput.integrable_exp (h : IsInput L f) :
    Integrable (fun x => Real.exp (f x)) (gaussian d) :=
  (h.observed le_rfl (le_refl 0)).integrable_exp

theorem IsObserved.probability (h : IsObserved B ξ f) : IsProbabilityMeasure (target f) :=
  isProbabilityMeasure_tilted h.integrable_exp

theorem IsInput.probability (h : IsInput L f) : IsProbabilityMeasure (target f) :=
  isProbabilityMeasure_tilted h.integrable_exp

section Tilt
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u v : X → ℝ} {b : ℝ}

theorem tilted_real_apply (hu : Integrable (fun x => Real.exp (u x)) μ) (s : Set X) :
    (μ.tilted u).real s =
      (∫ x in s, Real.exp (u x) ∂μ) / ∫ x, Real.exp (u x) ∂μ := by
  rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_div,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))
      (integral_exp_pos hu).le)]

omit [IsProbabilityMeasure μ] in
theorem exp_integral_le (hu : Integrable (fun x => Real.exp (u x)) μ)
    (hv : Integrable (fun x => Real.exp (v x)) μ) (h : ∀ x, u x - v x ≤ b)
    (s : Set X) :
    (∫ x in s, Real.exp (u x) ∂μ) ≤ Real.exp b * ∫ x in s, Real.exp (v x) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono (hu.restrict) (hv.restrict.const_mul _)
  intro x
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith [h x]

theorem tilted_real_le_of_close (hu : Integrable (fun x => Real.exp (u x)) μ)
    (hv : Integrable (fun x => Real.exp (v x)) μ) (h : ∀ x, |u x - v x| ≤ b)
    (s : Set X) :
    (μ.tilted u).real s ≤ Real.exp (2*b) * (μ.tilted v).real s := by
  have h1 := exp_integral_le hu hv (fun x => (abs_le.mp (h x)).2) s
  have h2 := exp_integral_le hv hu (b := b)
    (fun x => by linarith [(abs_le.mp (h x)).1]) Set.univ
  rw [setIntegral_univ, setIntegral_univ] at h2
  rw [tilted_real_apply hu, tilted_real_apply hv, two_mul, Real.exp_add,
    ← mul_div_assoc, div_le_div_iff₀ (integral_exp_pos hu) (integral_exp_pos hv)]
  exact (mul_le_mul h1 h2 (integral_exp_pos hv).le
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))).trans_eq
      (by ring)

theorem tv_tilted_of_close (hu : Integrable (fun x => Real.exp (u x)) μ)
    (hv : Integrable (fun x => Real.exp (v x)) μ) (h : ∀ x, |u x - v x| ≤ b)
    (hb : 0 ≤ b) :
    TVLe (μ.tilted u) (μ.tilted v) (Real.exp (2*b) - 1) := by
  have := isProbabilityMeasure_tilted hu
  have := isProbabilityMeasure_tilted hv
  intro s _
  have he : 0 ≤ Real.exp (2*b) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  apply abs_le.mpr
  constructor
  · have h' : ∀ x, |v x - u x| ≤ b := fun x => (abs_sub_comm _ _).trans_le (h x)
    linarith [tilted_real_le_of_close hv hu h' s,
      mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ.tilted u) (s := s)) he]
  · linarith [tilted_real_le_of_close hu hv h s,
      mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ.tilted v) (s := s)) he]

end Tilt
end GaussianTilts
