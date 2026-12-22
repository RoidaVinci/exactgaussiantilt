module

public import GaussianTilts.TransportSplit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! One-coordinate disintegration. The additive oscillation error remains equal
to two after marginalization, independently of the number of eliminated coordinates. -/

variable {d : ℕ} {L : ℝ} {u : Space (d+1) → ℝ}

def Oscillation {d : ℕ} (L : ℝ) (u : Space d → ℝ) : Prop :=
  ∀ x y, u y - u x ≤ L * ‖y-x‖ + 2

def marginal (u : Space (d+1) → ℝ) (x : Space d) : ℝ :=
  Real.log (∫ a, Real.exp (u (join x a)) ∂seedLaw)

def conditional (u : Space (d+1) → ℝ) (x : Space d) (a : ℝ) : ℝ :=
  u (join x a) - marginal u x

theorem marginal_measurable (hu : Measurable u) : Measurable (marginal u) := by
  have hm : Measurable (Function.uncurry (fun x : Space d => fun a =>
      Real.exp (u (join x a)))) := (hu.comp join_continuous.measurable).exp
  exact (hm.stronglyMeasurable.integral_prod_right (ν := seedLaw)).measurable.log

theorem conditional_measurable (hu : Measurable u) :
    Measurable (Function.uncurry (conditional u)) :=
  (hu.comp join_continuous.measurable).sub ((marginal_measurable hu).comp measurable_fst)

theorem decompose (u : Space (d+1) → ℝ) (x : Space d) (a : ℝ) :
    u (join x a) = marginal u x + conditional u x a := by
  unfold conditional
  ring

theorem abs_exp_gaussian (L : ℝ) : Integrable (fun a => Real.exp (L*|a|)) seedLaw := by
  have h₁ : Integrable (fun a => Real.exp (L*a)) seedLaw := integrable_exp_mul_gaussianReal _
  have h₂ : Integrable (fun a => Real.exp (-L*a)) seedLaw := integrable_exp_mul_gaussianReal _
  refine (h₁.add h₂).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, neg_mul, mul_neg]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem section_integrable (hu : Measurable u) (hl : Oscillation L u) (x : Space d) :
    Integrable (fun a => Real.exp (u (join x a))) seedLaw := by
  have hm : Measurable (join x) := join_measurable measurable_const measurable_id
  refine ((abs_exp_gaussian L).const_mul (Real.exp (2+u (join x 0)))).mono'
    (hu.comp hm).exp.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  have h := hl (join x 0) (join x a)
  rw [join_norm_eq', sub_zero, Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  linarith

theorem marginal_exp (hu : Measurable u) (hl : Oscillation L u) (x : Space d) :
    Real.exp (marginal u x) = ∫ a, Real.exp (u (join x a)) ∂seedLaw :=
  Real.exp_log (integral_exp_pos (section_integrable hu hl x))

theorem marginal_lintegral (hu : Measurable u) (hl : Oscillation L u) (x : Space d) :
    density (marginal u x) = ∫⁻ a, density (u (join x a)) ∂seedLaw := by
  rw [density, marginal_exp hu hl]
  exact ofReal_integral_eq_lintegral_ofReal (section_integrable hu hl x)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)

theorem marginal_oscillation (hu : Measurable u) (hl : Oscillation L u) :
    Oscillation L (marginal u) := by
  intro x y
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, marginal_exp hu hl,
    marginal_exp hu hl, ← integral_const_mul]
  apply integral_mono (section_integrable hu hl y) ((section_integrable hu hl x).const_mul _)
  intro a
  have h := hl (join x a) (join y a)
  rw [join_norm_eq] at h
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem marginal_normalized (hu : Normalized (gaussian (d+1)) u) (hl : Oscillation L u) :
    Normalized (gaussian d) (marginal u) := by
  refine ⟨marginal_measurable hu.measurable, ?_⟩
  have hm : Measurable (fun z => density (u z)) := density_measurable.comp hu.measurable
  rw [← hu.mass, lintegral_join hm]
  exact lintegral_congr (marginal_lintegral hu.measurable hl)

theorem conditional_normalized (hu : Measurable u) (hl : Oscillation L u) (x : Space d) :
    Normalized seedLaw (conditional u x) := by
  have hm : Measurable (join x) := join_measurable measurable_const measurable_id
  refine ⟨(hu.comp hm).sub_const _, ?_⟩
  simp only [conditional, sub_eq_add_neg, density_add]
  rw [lintegral_mul_const' _ _ (density_finite _), ← marginal_lintegral hu hl,
    density_neg, ENNReal.mul_inv_cancel (density_pos _).ne' (density_finite _)]

end GaussianTilts.Transport
