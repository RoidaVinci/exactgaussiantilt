module

public import GaussianTilts.Cap

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {d : ℕ} {L h R M a : ℝ} {v : Space d}

def badRadius (d : ℕ) (a : ℝ) : Set (Space d) :=
  {x | a ≤ |‖x‖ - Real.sqrt d|}

theorem badRadius_measurable : MeasurableSet (badRadius d a) := by
  unfold badRadius
  measurability

def radialError (a : ℝ) := radialVariance / a^2
def massLower (L h M a : ℝ) :=
  capZ L h - radialError a * Real.exp (L*M) - Real.exp (-(L*M)) * capZ (2*L) h

/-- A pointwise domination giving a quantitative uniform-integrability estimate.
The two errors control a radial deviation and a large one-dimensional projection. -/
theorem cutoff_pointwise (hL : 0 ≤ L) (hR : Real.sqrt d + a + M ≤ R)
    (x : Space d) :
    Real.exp (hinge L h (project v x)) ≤
      Real.exp (capPotential L h R v x) +
      (badRadius d a).indicator (fun _ => Real.exp (L*M)) x +
      Real.exp (-(L*M)) * Real.exp (hinge (2*L) h (project v x)) := by
  have hi : 0 ≤ (badRadius d a).indicator (fun _ => Real.exp (L*M)) x :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  by_cases hl : max (project v x - h) 0 ≤ M
  · apply le_add_of_le_of_nonneg _ (by positivity)
    by_cases he : x ∈ badRadius d a
    · rw [Set.indicator_of_mem he]
      exact le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hL))
    · have hx : |‖x‖ - Real.sqrt d| < a := lt_of_not_ge he
      have hr : M ≤ R - ‖x‖ := by linarith [(abs_lt.mp hx).2]
      rw [capPotential, min_eq_left (hl.trans (hr.trans (le_max_left _ _)))]
      exact le_add_of_nonneg_right hi
  · apply le_add_of_nonneg_of_le (add_nonneg (Real.exp_pos _).le hi)
    rw [← Real.exp_add, Real.exp_le_exp, hinge, hinge]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hl) hL]

theorem projected_hinge_integrable (hv : ‖v‖ = 1) (L h : ℝ) :
    Integrable (fun x => Real.exp (hinge L h (project v x))) (gaussian d) := by
  have hi := hinge_integrable L h
  rw [← project_map hv] at hi
  exact hi.comp_measurable (project_continuous v).measurable

theorem projected_hinge_Z (hv : ‖v‖ = 1) (L h : ℝ) :
    (∫ x, Real.exp (hinge L h (project v x)) ∂gaussian d) = capZ L h :=
  (project_integral hv (hinge_continuous L h).rexp.measurable).trans (hinge_Z _ _)

theorem mass_lower (hd : 0 < d) (hL : 0 ≤ L) (hv : ‖v‖ = 1) (ha : 0 < a)
    (hR : Real.sqrt d + a + M ≤ R) :
    massLower L h M a ≤ ∫ x, Real.exp (capPotential L h R v x) ∂gaussian d := by
  have h₁ := (cap_lipschitz (R := R) (h := h) hL hv).integrable_exp
  have h₂ := (integrable_const (μ := gaussian d) (Real.exp (L*M))).indicator
    (badRadius_measurable (a := a))
  have h₃ := (projected_hinge_integrable hv (2*L) h).const_mul (Real.exp (-(L*M)))
  have hb := integral_mono (projected_hinge_integrable hv L h) ((h₁.add h₂).add h₃)
    (cutoff_pointwise hL hR)
  rw [projected_hinge_Z hv, integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂,
    integral_indicator_const _ badRadius_measurable, smul_eq_mul, integral_const_mul,
    projected_hinge_Z hv] at hb
  have herr : (gaussian d).real (badRadius d a) ≤ radialError a := radial_tail hd ha
  unfold massLower
  linarith [mul_le_mul_of_nonneg_right herr (Real.exp_pos (L*M)).le]

theorem outside_cap (hd : 0 < d) (hv : ‖v‖ = 1) (ha : 0 < a)
    (hR : Real.sqrt d + a ≤ R) :
    (∫ x in (cap h R v)ᶜ, Real.exp (capPotential L h R v x) ∂gaussian d) ≤
      Phi h + radialError a := by
  have hs : (cap h R v)ᶜ ⊆ (project v ⁻¹' Set.Iic h) ∪ badRadius d a := by
    intro x hx
    by_cases hp : project v x ≤ h
    · exact Or.inl hp
    · have hr : R ≤ ‖x‖ := not_lt.mp fun hr => hx ⟨lt_of_not_ge hp, hr⟩
      exact Or.inr ((show a ≤ ‖x‖ - Real.sqrt d by linarith).trans (le_abs_self _))
  calc
    _ = ∫ _x in (cap h R v)ᶜ, (1:ℝ) ∂gaussian d := by
      refine setIntegral_congr_fun (cap_measurable v).compl ?_
      intro x hx
      simp only [cap_vanishes (show x ∉ cap h R v from hx), Real.exp_zero]
    _ = (gaussian d).real (cap h R v)ᶜ := by simp
    _ ≤ _ := (measureReal_mono hs).trans <| (measureReal_union_le _ _).trans
      (add_le_add (project_real hv measurableSet_Iic).le (radial_tail hd ha))

theorem cap_probability_lower (hd : 0 < d) (hL : 0 ≤ L) (hv : ‖v‖ = 1)
    (ha : 0 < a) (hM : 0 ≤ M) (hR : Real.sqrt d + a + M ≤ R)
    (hz : 0 < massLower L h M a) :
    1 - (Phi h + radialError a) / massLower L h M a ≤
      (target (capPotential L h R v)).real (cap h R v) := by
  have hf := cap_lipschitz (R := R) (h := h) hL hv
  have := hf.probability
  rw [← sub_le_comm, ← probReal_compl_eq_one_sub (cap_measurable v), target,
    tilted_real_apply hf.integrable_exp]
  exact div_le_div₀ (add_nonneg (Phi_pos _).le (div_nonneg radialVariance_nonneg (sq_nonneg _)))
    (outside_cap hd hv ha (by linarith)) hz (mass_lower hd hL hv ha hR)

end GaussianTilts
