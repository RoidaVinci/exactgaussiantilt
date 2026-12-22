module

public import GaussianTilts.TransportTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! The transport bound for arbitrary C¹ tests in extended reals, and its
ordinary integral form whenever the gradient energy is finite. -/

variable {d : ℕ} {g : Space d → ℝ} {x : Space d} {μ : Measure (Space d)} {n : ℕ}
variable {b L ξ : ℝ} {f : Space d → ℝ}

theorem nu_lintegral (hf : IsObserved (L^2) ξ f) (b : ℝ) (hg : ContDiff ℝ 1 g) :
    (∫⁻ z, ENNReal.ofReal (energy g z) ∂nu f b) =
      ∫⁻ z, ENNReal.ofReal (mixtureEnergy g (centered f) b z) ∂gaussian d := by
  have h : Measurable (fun z => ENNReal.ofReal (1 + Real.exp (b+centered f z))) := by
    have := (centered_normalized hf).measurable
    fun_prop
  rw [nu_as_density hf, lintegral_withDensity_eq_lintegral_mul _ h
    (energy_continuous hg).measurable.ennreal_ofReal]
  exact lintegral_congr fun z => (ENNReal.ofReal_mul
    (show 0 ≤ 1 + Real.exp (b + centered f z) by positivity)).symm

theorem trace_all (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f) :
    ∃ T : Space d → Space d, Measurable T ∧ (gaussian d).map T = target f ∧
      ∀ b : ℝ, 0 ≤ b → ∀ g : Space d → ℝ, ContDiff ℝ 1 g →
        (∫⁻ x, ENNReal.ofReal ((g (T x)-g x)^2) ∂gaussian d) ≤
          ENNReal.ofReal (traceBound L b) * ∫⁻ z, ENNReal.ofReal (energy g z) ∂nu f b := by
  have hn := centered_normalized hf
  have ho := centered_oscillation hL hξ hf
  obtain ⟨T,hT,hmap,hD⟩ := exists_triangular hn ho
  refine ⟨T,hT,hmap.trans (target_eq_reweight hf.integrable_exp).symm, ?_⟩
  intro b hb g hg
  rw [nu_lintegral hf b hg]
  exact trace_lintegral hL hb ho hg hn.measurable hT hD

theorem trace_finite (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f) :
    ∃ T : Space d → Space d, Measurable T ∧ (gaussian d).map T = target f ∧
      ∀ b : ℝ, 0 ≤ b → ∀ g : Space d → ℝ, ContDiff ℝ 1 g →
        Integrable (fun x => ‖fderiv ℝ g x‖^2) (nu f b) →
        Integrable (fun x => (g (T x) - g x)^2) (gaussian d) ∧
        (∫ x, (g (T x)-g x)^2 ∂gaussian d) ≤
          traceBound L b * ∫ z, ‖fderiv ℝ g z‖^2 ∂nu f b := by
  obtain ⟨T,hT,hmap,h⟩ := trace_all hL hξ hf
  refine ⟨T,hT,hmap,fun b hb g hg hi => ?_⟩
  have h₁ := h b hb g hg
  have h₂ := (traceBound_positive (b:=b) hL).le
  have h₃ : 0 ≤ ∫ z, energy g z ∂nu f b := integral_nonneg (energy_nonneg g)
  change Integrable (energy g) (nu f b) at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (energy_nonneg g)),
    ← ENNReal.ofReal_mul h₂] at h₁
  have hp : 0 ≤ᵐ[gaussian d] (fun x => (g (T x)-g x)^2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hi' : Integrable (fun x => (g (T x)-g x)^2) (gaussian d) :=
    ⟨(((hg.continuous.measurable.comp hT).sub hg.continuous.measurable).pow_const
      (2:ℕ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr (h₁.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hp,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg h₂ h₃)] at h₁
  exact ⟨hi',h₁⟩

end GaussianTilts.Transport
