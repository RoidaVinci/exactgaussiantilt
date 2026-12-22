module

public import GaussianTilts.TransportWeights

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! The two orders of integration, with numerical constants. -/

variable {L b r u : ℝ}

abbrev timeInterval := Ioo (0:ℝ) 1
abbrev timeLaw : Measure ℝ := volume.restrict timeInterval

private theorem integrable_of_pos_integral {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : 0 < ∫ t, f t ∂μ) : Integrable f μ := by
  by_contra hn
  exact h.ne' (integral_undef hn)

theorem inv_sqrt_integral : (∫ t, (Real.sqrt t)⁻¹ ∂timeLaw) = 2 := by
  calc
    _ = ∫ t in timeInterval, t ^ (-(1/2):ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
    _ = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
      norm_num

theorem inv_sqrt_comp_integral : (∫ t, (Real.sqrt (1-t))⁻¹ ∂timeLaw) = 2 := by
  rw [timeLaw, timeInterval, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left
      (fun t => (Real.sqrt t)⁻¹), sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact inv_sqrt_integral

theorem edge_integral (L : ℝ) :
    (∫ t, edge L t ∂timeLaw) = (L+8) * Real.exp (1+3*L^2/64) := by
  have h₀ : Integrable (fun _ => L) timeLaw := integrable_const _
  have h₁ := (integrable_of_pos_integral
    (inv_sqrt_integral.symm ▸ (by norm_num : (0:ℝ) < 2) :
      0 < ∫ t, (Real.sqrt t)⁻¹ ∂timeLaw)).const_mul 2
  have h₂ := (integrable_of_pos_integral
    (inv_sqrt_comp_integral.symm ▸ (by norm_num : (0:ℝ) < 2) :
      0 < ∫ t, (Real.sqrt (1-t))⁻¹ ∂timeLaw)).const_mul 2
  have ha : Integrable (fun x => L + 2*(Real.sqrt x)⁻¹) timeLaw := h₀.add h₁
  unfold edge
  rw [integral_mul_const, integral_add ha h₂, integral_add h₀ h₁,
    integral_const_mul, integral_const_mul, inv_sqrt_integral, inv_sqrt_comp_integral]
  simp [timeLaw, timeInterval, Real.volume_real_Ioo]
  ring

theorem edge_integrable (hL : 1 ≤ L) : Integrable (edge L) timeLaw := by
  apply integrable_of_pos_integral
  rw [edge_integral]
  exact mul_pos (by linarith) (Real.exp_pos _)

theorem abs_exp_integral : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  have h₁ : EqOn Real.exp (fun x => Real.exp (-|x|)) (Iic (0:ℝ)) := fun x hx => by
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  have h₂ : EqOn (fun x => Real.exp (-x)) (fun x => Real.exp (-|x|)) (Ioi (0:ℝ)) :=
    fun x hx => by simp [abs_of_pos (mem_Ioi.mp hx)]
  have h := ((integrableOn_exp_Iic 0).congr_fun h₁ measurableSet_Iic).union
    ((integrableOn_exp_neg_Ioi 0).congr_fun h₂ measurableSet_Ioi)
  rw [Iic_union_Ioi, integrableOn_univ] at h
  rw [← integral_add_compl measurableSet_Iic h, compl_Iic,
    ← setIntegral_congr_fun measurableSet_Iic h₁,
    ← setIntegral_congr_fun measurableSet_Ioi h₂, integral_exp_Iic_zero, integral_exp_neg_Ioi_zero]
  norm_num

theorem affine_integral (g : ℝ → ℝ) (a c : ℝ) :
    (∫ t : ℝ, g (a*t+c)) = |a⁻¹| * ∫ z, g z := by
  rw [Measure.integral_comp_mul_left (fun z => g (z+c)), smul_eq_mul, integral_add_right_eq_self]

theorem fixed_middle_integral (hL : 1 ≤ L) (hr : 0 < r) :
    (∫ t, fixedMiddle L b r u t) = (16/L)*Real.exp (1 + L^2/16 - b/8) := by
  have hpos : 0 < L := by linarith
  have he : ∀ t, Real.exp (-|shift L b r u t|/8) =
      Real.exp (-|(L*r/8)*t + (u+b-L*r-2)/8|) := by
    intro t
    rw [show (L*r/8)*t + (u+b-L*r-2)/8 = shift L b r u t / 8 from by unfold shift; ring,
      abs_div, abs_of_pos (by norm_num : (0:ℝ)<8), neg_div]
  unfold fixedMiddle
  simp_rw [he]
  rw [integral_const_mul, affine_integral (fun x => Real.exp (-|x|)), abs_exp_integral,
    abs_of_pos (by positivity)]
  field_simp
  ring

theorem middle_integral (hL : 1 ≤ L) :
    (∫ t, middle L b t) = (18*Real.sqrt π)*Real.exp (1 + L^2/16 - b/8) := by
  have hpos : 0 < L := by linarith
  have hg : (∫ z : ℝ, Real.exp (-z^2)) = Real.sqrt π := by
    simpa using integral_gaussian 1
  have he : ∀ t, L/2*(t-1/2) = (L/2)*t + (-L/4) := by intro t; ring
  unfold middle
  simp_rw [he]
  rw [integral_const_mul, affine_integral (fun z => Real.exp (-z^2)), hg,
    abs_of_pos (by positivity)]
  field_simp
  ring

theorem middle_integrable (hL : 1 ≤ L) : Integrable (middle L b) volume := by
  apply integrable_of_pos_integral
  rw [middle_integral hL]
  positivity

theorem envelope_integrable (hL : 1 ≤ L) : Integrable (envelope L b) timeLaw :=
  (edge_integrable hL).add ((middle_integrable hL).restrict)

theorem fixedMiddle_integrable (L b r u : ℝ) : Integrable (fixedMiddle L b r u) timeLaw := by
  have hc : Continuous (fixedMiddle L b r u) := by
    unfold fixedMiddle shift
    fun_prop
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem weight_integrable (L b r u : ℝ) : Integrable (weight L b r u) timeLaw := by
  have hc : Continuous (weight L b r u) := by
    unfold weight loss s shift
    fun_prop
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem fixedMiddle_time (hL : 1 ≤ L) (hr : 0 ≤ r) :
    (∫ t, fixedMiddle L b r u t ∂timeLaw) ≤ (16/L)*Real.exp (1 + L^2/16 - b/8) := by
  have hpos : 0 < L := by linarith
  rcases hr.eq_or_lt with he|hr
  · subst r
    simp only [fixedMiddle, zero_mul, integral_zero]
    positivity
  rw [← fixed_middle_integral (u := u) hL hr]
  refine setIntegral_le_integral (integrable_of_pos_integral ?_)
    (Eventually.of_forall fun _ => fixedMiddle_nonneg hr.le)
  rw [fixed_middle_integral hL hr]
  positivity

theorem middle_time (hL : 1 ≤ L) :
    (∫ t, middle L b t ∂timeLaw) ≤ (18*Real.sqrt π)*Real.exp (1 + L^2/16 - b/8) := by
  rw [← middle_integral hL]
  exact setIntegral_le_integral (middle_integrable hL)
    (Eventually.of_forall fun _ => middle_nonneg hL)

end GaussianTilts.Transport
