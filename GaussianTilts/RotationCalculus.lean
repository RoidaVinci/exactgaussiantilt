module

public import GaussianTilts.GaussianBasics

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Interpolation
variable {d : ℕ}

/-- A bounded Lipschitz test function. Rademacher differentiability suffices. -/
structure Test (d : ℕ) where
  f : Space d → ℝ
  K : ℝ≥0
  A : ℝ
  lip : LipschitzWith K f
  bound : ∀ x, |f x| ≤ A

namespace Test
instance : CoeFun (Test d) (fun _ => Space d → ℝ) := ⟨Test.f⟩

variable (H : Test d)

@[fun_prop] theorem continuous : Continuous H.f := H.lip.continuous
@[fun_prop] theorem measurable : Measurable H.f := H.continuous.measurable
theorem nonneg : 0 ≤ H.A := (abs_nonneg _).trans (H.bound 0)
theorem int : Integrable H.f (gaussian d) :=
  (integrable_const H.A).mono' H.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using H.bound x)
theorem diff : ∀ᵐ x ∂gaussian d, DifferentiableAt ℝ H.f x := gaussian_differentiable_ae H.lip
theorem fd_le (x : Space d) : ‖fderiv ℝ H.f x‖ ≤ H.K :=
  norm_fderiv_le_of_lipschitz ℝ H.lip

theorem integrable_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Space d} (hX : Measurable X) {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable (fun z => H (X z) * g z) μ := by
  refine (hg.norm.const_mul H.A).mono' (((H.measurable.comp hX).aestronglyMeasurable).mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using H.bound (X z)) (norm_nonneg _)

end Test

theorem eval_deriv_measurable {Ω : Type*} [MeasurableSpace Ω] (H : Space d → ℝ)
    {X V : Ω → Space d} (hX : Measurable X) (hV : Measurable V) :
    Measurable (fun z => fderiv ℝ H (X z) (V z)) := by
  have he : Continuous fun z : (Space d →L[ℝ] ℝ) × Space d => z.1 z.2 :=
    continuous_fst.clm_apply continuous_snd
  exact he.measurable.comp (((measurable_fderiv ℝ H).comp hX).prodMk hV)

def radius (z : Pair d) : ℝ := ‖z.1‖ + ‖z.2‖
theorem radius_nonneg (z : Pair d) : 0 ≤ radius z := by unfold radius; positivity

theorem radius_memLp (d : ℕ) : MemLp radius 2 (pairLaw d) := by
  have h := (IsGaussian.memLp_id (gaussian d) 2 (by norm_num)).norm
  exact (h.comp_fst (gaussian d)).add (h.comp_snd (gaussian d))

theorem norm_arc_le (z : Pair d) (t : ℝ) : ‖arc t z‖ ≤ radius z := by
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem norm_velocity_le (z : Pair d) (t : ℝ) : ‖velocity t z‖ ≤ radius z := by
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

theorem arc_dist (z : Pair d) (u t : ℝ) :
    dist (arc u z) (arc t z) ≤ radius z * dist u t := by
  have hl : LipschitzWith (radius z).toNNReal (fun s => arc s z) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x => (arc_deriv x z).differentiableAt)
      (fun x => ?_)
    rw [(arc_deriv x z).deriv]
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ (radius_nonneg z)] using norm_velocity_le z x)
  simpa only [Real.coe_toNNReal _ (radius_nonneg z)] using hl.dist_le_mul u t

theorem velocity_dist (z : Pair d) (u t : ℝ) :
    dist (velocity u z) (velocity t z) ≤ radius z * dist u t := by
  have hl : LipschitzWith (radius z).toNNReal (fun s => velocity s z) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x => (velocity_deriv x z).differentiableAt)
      (fun x => ?_)
    rw [(velocity_deriv x z).deriv]
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ (radius_nonneg z)] using norm_arc_le z x)
  simpa only [Real.coe_toNNReal _ (radius_nonneg z)] using hl.dist_le_mul u t

theorem test_cov_deriv (G H : Test d) (t : ℝ) :
    Integrable (fun z => G z.1 * fderiv ℝ H.f (arc t z) (velocity t z)) (pairLaw d) ∧
    HasDerivAt (fun u => ∫ z, G z.1 * H (arc u z) ∂pairLaw d)
      (∫ z, G z.1 * fderiv ℝ H.f (arc t z) (velocity t z) ∂pairLaw d) t := by
  let B := fun z : Pair d => G.A * H.K * radius z
  have hi : Integrable (fun z => H (arc t z)) (pairLaw d) :=
    ((arc_law t).integrable_comp H.measurable.aestronglyMeasurable).mpr H.int
  refine hasDerivAt_integral_of_dominated_loc_of_lip (F := fun u z => G z.1 * H (arc u z))
    (s := Set.univ) (bound := B) univ_mem
    (Eventually.of_forall fun u => Measurable.aestronglyMeasurable (by fun_prop))
    (G.integrable_mul measurable_fst hi)
    ((G.measurable.comp measurable_fst).mul (eval_deriv_measurable H.f
      (arc_continuous _).measurable (velocity_continuous _).measurable)).aestronglyMeasurable
    ?_ (((radius_memLp d).integrable (by norm_num)).const_mul _) ?_
  · refine Eventually.of_forall fun z => LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    have hA := G.nonneg
    have hρ := radius_nonneg z
    rw [Real.coe_nnabs, abs_of_nonneg (show 0 ≤ B z by unfold B; positivity),
      Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    unfold B
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul (G.bound _) ((H.lip.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (arc_dist z u v) H.K.coe_nonneg)) dist_nonneg hA
  · filter_upwards [(arc_law t).quasiMeasurePreserving.ae H.diff] with z hz
    exact (hz.hasFDerivAt.comp_hasDerivAt t (arc_deriv t z)).const_mul _

end Interpolation
end GaussianTilts
