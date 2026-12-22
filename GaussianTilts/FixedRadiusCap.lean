module

public import GaussianTilts.FixedRadiusTail

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Fixed

variable {d : ℕ} {L h t : ℝ} {v : Space d}

/-- A single fixed query can land inside a random cap only after a large
one-dimensional projection or an exceptional deviation of the radius. -/
theorem hit_bound (hL : 1 ≤ L) (hh : 0 < h) (ht : 0 < t)
    (he : t*(√d + 15*L) ≤ h*(√d - 12*L)) (x : Space d) :
    (gaussian d) {g | x ∈ hiddenCap h (√d + 15*L) g} ≤ ENNReal.ofReal (tail t + err L) := by
  by_cases hx : x = 0
  · have he' : {g | x ∈ hiddenCap h (√d + 15*L) g} = ∅ := by
      ext g
      simp [hiddenCap,cap,project,hx,hh.not_gt]
    simp [he']
  let S := project (unitDir x) ⁻¹' Set.Ioi t
  have hs : {g | x ∈ hiddenCap h (√d + 15*L) g} ⊆ S ∪ badRadius d (12*L) := by
    intro g hg
    by_cases hE : g ∈ badRadius d (12*L)
    · exact Or.inr hE
    have hng : |‖g‖ - √d| < 12*L := not_le.mp hE
    exact Or.inl (projected_hit hh ht
      (he.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hng).1]) hh.le)) hg)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (add_pos (tail_pos _) (err_pos _)).le]
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (project_real (norm_unitDir hx) measurableSet_Ioi).le (exception d hL)

theorem normalizer_lower (hL : 1 ≤ L) (hv : ‖v‖ = 1) :
    mass L h ≤ ∫ x, Real.exp (capPotential L h (√d + 15*L) v x) ∂gaussian d := by
  have hL₀ : 0 ≤ L := by linarith
  have hR : √d + 12*L + 3*L ≤ √d + 15*L := by linarith
  have h₁ := (cap_lipschitz (R := √d + 15*L) (h := h) hL₀ hv).integrable_exp
  have h₂ := (integrable_const (μ := gaussian d) (Real.exp (L*(3*L)))).indicator
    (badRadius_measurable (a := 12*L))
  have h₃ := (projected_hinge_integrable hv (2*L) h).const_mul (Real.exp (-(L*(3*L))))
  have hb := integral_mono (projected_hinge_integrable hv L h) ((h₁.add h₂).add h₃)
    (cutoff_pointwise hL₀ hR)
  rw [projected_hinge_Z hv, integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂,
    integral_indicator_const _ badRadius_measurable, smul_eq_mul, integral_const_mul,
    projected_hinge_Z hv] at hb
  unfold mass
  linarith only [hb, mul_le_mul_of_nonneg_right (exception d hL) (Real.exp_pos (L*(3*L))).le]

theorem complement_upper (hL : 1 ≤ L) (hv : ‖v‖ = 1) :
    (∫ x in (cap h (√d+15*L) v)ᶜ, Real.exp (capPotential L h (√d+15*L) v x) ∂gaussian d) ≤
      Phi h + err L := by
  let R := √d + 15*L
  have hs : (cap h R v)ᶜ ⊆ (project v ⁻¹' Set.Iic h) ∪ badRadius d (12*L) := by
    intro x hx
    by_cases hp : project v x ≤ h
    · exact Or.inl hp
    · have hr : R ≤ ‖x‖ := not_lt.mp fun hr => hx ⟨lt_of_not_ge hp, hr⟩
      unfold R at hr
      exact Or.inr ((show 12*L ≤ ‖x‖ - Real.sqrt d by linarith).trans (le_abs_self _))
  calc
    _ = ∫ _x in (cap h R v)ᶜ, (1:ℝ) ∂gaussian d := by
      refine setIntegral_congr_fun (cap_measurable v).compl ?_
      intro x hx
      simp only [cap_vanishes (show x ∉ cap h R v from hx), Real.exp_zero, R]
    _ = (gaussian d).real (cap h R v)ᶜ := by simp
    _ ≤ _ := (measureReal_mono hs).trans <| (measureReal_union_le _ _).trans
      (add_le_add (project_real hv measurableSet_Iic).le (exception d hL))

theorem probability_lower (hL : 1 ≤ L) (hv : ‖v‖ = 1) (hz : 0 < mass L h) :
    1 - (Phi h + err L) / mass L h ≤
      (target (capPotential L h (√d+15*L) v)).real (cap h (√d+15*L) v) := by
  have hf := cap_lipschitz (R := √d+15*L) (h := h) (show 0 ≤ L by linarith) hv
  have := hf.probability
  rw [← sub_le_comm, ← probReal_compl_eq_one_sub (cap_measurable v), target,
    tilted_real_apply hf.integrable_exp]
  exact div_le_div₀ (add_pos (Phi_pos _) (err_pos _)).le (complement_upper hL hv) hz
    (normalizer_lower hL hv)

end GaussianTilts.Fixed
