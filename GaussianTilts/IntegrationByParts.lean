module

public import GaussianTilts.RotationCalculus

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Interpolation
variable {d : ℕ}

private theorem drift_bound (H : Test d) (ℓ : StrongDual ℝ (Space d))
    (z : Pair d) (u v : ℝ) :
    dist (H (arc u z) * ℓ (velocity u z)) (H (arc v z) * ℓ (velocity v z)) ≤
      ((H.K : ℝ) * ‖ℓ‖ * radius z ^ 2 + H.A * ‖ℓ‖ * radius z) * dist u v := by
  have hρ := radius_nonneg z
  have hA := H.nonneg
  have h₁ : |H (arc u z) - H (arc v z)| ≤ (H.K : ℝ) * (radius z * dist u v) := by
    rw [← Real.dist_eq]
    exact (H.lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (arc_dist z _ _)
      H.K.coe_nonneg)
  have h₂ : |ℓ (velocity u z)| ≤ ‖ℓ‖ * radius z := by
    rw [← Real.norm_eq_abs]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_velocity_le _ _) (norm_nonneg _))
  have h₃ : |ℓ (velocity u z) - ℓ (velocity v z)| ≤ ‖ℓ‖ * (radius z * dist u v) := by
    rw [← map_sub, ← Real.norm_eq_abs]
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact velocity_dist _ _ _
  rw [Real.dist_eq, show H (arc u z) * ℓ (velocity u z) - H (arc v z) * ℓ (velocity v z) =
    (H (arc u z) - H (arc v z)) * ℓ (velocity u z) +
      H (arc v z) * (ℓ (velocity u z) - ℓ (velocity v z)) from by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
    (mul_le_mul (H.bound _) h₃ (abs_nonneg _) hA)).trans_eq (by ring)

theorem linear_integrable (ℓ : StrongDual ℝ (Space d)) : Integrable ℓ (gaussian d) :=
  IsGaussian.integrable_dual _ _

theorem test_linear_int (H : Test d) (ℓ : StrongDual ℝ (Space d)) :
    Integrable (fun z : Space d => H z * ℓ z) (gaussian d) :=
  H.integrable_mul measurable_id (linear_integrable ℓ)

theorem rotation_cancel (H : Test d) (ℓ : StrongDual ℝ (Space d)) :
    let D := fun z : Pair d =>
      fderiv ℝ H.f z.1 z.2 * ℓ z.2 - H z.1 * ℓ z.1
    Integrable D (pairLaw d) ∧ (∫ z, D z ∂pairLaw d) = 0 := by
  let D := fun z : Pair d =>
    fderiv ℝ H.f z.1 z.2 * ℓ z.2 - H z.1 * ℓ z.1
  let F := fun u (z : Pair d) => H (arc u z) * ℓ (velocity u z)
  let B := fun z : Pair d => (H.K : ℝ) * ‖ℓ‖ * radius z ^ 2 + H.A * ‖ℓ‖ * radius z
  have hmn : Measurable D :=
    ((eval_deriv_measurable H.f measurable_fst measurable_snd).mul
      (ℓ.continuous.measurable.comp measurable_snd)).sub
        ((H.measurable.comp measurable_fst).mul (ℓ.continuous.measurable.comp measurable_fst))
  have hd : ∀ᵐ z ∂pairLaw d, HasDerivAt (fun u => F u z) (D z) 0 := by
    filter_upwards [(measurePreserving_fst (μ := gaussian d)
      (ν := gaussian d)).quasiMeasurePreserving.ae H.diff] with z hz
    have hza : DifferentiableAt ℝ H.f (arc 0 z) := by simpa [arc] using hz
    have hder := (hza.hasFDerivAt.comp_hasDerivAt 0 (arc_deriv 0 z)).mul
      (ℓ.hasFDerivAt.comp_hasDerivAt 0 (velocity_deriv 0 z))
    simpa only [F,D, Function.comp_def, arc, velocity, Real.cos_zero, Real.sin_zero,
      neg_zero, one_smul, zero_smul, add_zero, zero_add, map_neg, mul_neg, sub_eq_add_neg,
      Pi.mul_def] using hder
  have hB : Integrable B (pairLaw d) :=
    (((radius_memLp d).integrable_sq).const_mul _).add
      (((radius_memLp d).integrable (by norm_num)).const_mul _)
  have h0 : Integrable (F 0) (pairLaw d) := by
    simpa [F,arc,velocity] using H.integrable_mul (μ := pairLaw d)
      measurable_fst ((linear_integrable ℓ).comp_snd (gaussian d))
  have hLip : ∀ᵐ z ∂pairLaw d,
      LipschitzOnWith (Real.nnabs (B z)) (fun u => F u z) Set.univ := by
    refine Eventually.of_forall fun z => LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    have hn : 0 ≤ B z := by
      have := H.nonneg
      have := radius_nonneg z
      unfold B
      positivity
    rw [Real.coe_nnabs, abs_of_nonneg hn]
    exact drift_bound H ℓ z u v
  obtain ⟨hi, ht⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (F := F)
    (s := Set.univ) (bound := B) univ_mem
    (Eventually.of_forall fun u => Measurable.aestronglyMeasurable (by unfold F; fun_prop))
    h0 hmn.aestronglyMeasurable hLip hB hd
  have hconst : (fun u => ∫ z, F u z ∂pairLaw d) =
      (fun _ : ℝ => ∫ z, H z.1 * ℓ z.2 ∂pairLaw d) := by
    funext u
    exact integral_rotation u (F := fun z => H z.1 * ℓ z.2) (by fun_prop)
  rw [hconst] at ht
  exact ⟨hi, ht.unique (hasDerivAt_const _ _)⟩

/-- Integration by parts using two independent copies and differentiation at zero
of the invariant rotation. The second variable contracts the two linear forms. -/
theorem ibp (H : Test d) (ℓ : StrongDual ℝ (Space d)) :
    (∫ x, H x * ℓ x ∂gaussian d) =
      ∫ x, (∫ y, fderiv ℝ H.f x y * ℓ y ∂gaussian d) ∂gaussian d := by
  have h₁ := (test_linear_int H ℓ).comp_fst (gaussian d)
  obtain ⟨hi,hz⟩ := rotation_cancel H ℓ
  have h₂ : Integrable (fun z : Pair d => fderiv ℝ H.f z.1 z.2 * ℓ z.2) (pairLaw d) := by
    simpa only [Pi.add_def, sub_add_cancel] using hi.add h₁
  rw [integral_sub h₂ h₁, integral_prod _ h₂] at hz
  have he := integral_prod (fun z : Pair d => H z.1 * ℓ z.1) h₁
  simp only [integral_const, probReal_univ, one_smul] at he
  exact he.symm.trans (sub_eq_zero.mp hz).symm

theorem ibp_bound (H : Test d) (ℓ : StrongDual ℝ (Space d)) :
    (∫ x, H x * ℓ x ∂gaussian d) ≤ (∫ x, ‖fderiv ℝ H.f x‖ * ‖ℓ‖ ∂gaussian d) := by
  have h₁ := (test_linear_int H ℓ).comp_fst (gaussian d)
  have h₂ : Integrable (fun z : Pair d => fderiv ℝ H.f z.1 z.2 * ℓ z.2) (pairLaw d) := by
    simpa only [Pi.add_def, sub_add_cancel] using (rotation_cancel H ℓ).1.add h₁
  have hD : Integrable (fun x => ‖fderiv ℝ H.f x‖) (gaussian d) :=
    (integrable_const (H.K:ℝ)).mono' (measurable_fderiv ℝ H.f).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_norm]; exact H.fd_le x)
  rw [ibp]
  exact integral_mono h₂.integral_prod_left (hD.mul_const _) (fun x => functional_cross _ _)

end Interpolation
end GaussianTilts
