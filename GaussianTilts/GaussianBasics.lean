module

public import GaussianTilts.Radial
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section
namespace GaussianTilts

theorem gaussian_abs_cont (d : ℕ) : gaussian d ≪ volume := by
  let g := gaussianPDFReal 0 1
  let f : (Fin d → ℝ) → ℝ := fun x => ∏ i, g (x i)
  have hi : Integrable f (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (f := fun _ => g) (fun _ => integrable_gaussianPDFReal 0 1)
  have he : (Measure.pi fun _ : Fin d => seedLaw) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x => ENNReal.ofReal (f x)) := by
    refine Measure.pi_eq ?_
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal
      (μ := (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi s)) hi.restrict
      (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]
    change ENNReal.ofReal (∫ x, f x ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
      (Set.univ.pi s)) = _
    rw [Measure.restrict_pi_pi, show f = (fun x => ∏ i, g (x i)) from rfl,
      integral_fintype_prod_eq_prod (fun _ : Fin d => g),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
    exact Finset.prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral _ one_ne_zero _).symm)
  rw [gaussian, ← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin d)).map_eq, he]
  exact (withDensity_absolutelyContinuous _ _).map (PiLp.volume_preserving_toLp _).measurable

theorem gaussian_differentiable_ae {d : ℕ} {K : ℝ≥0} {f : Space d → ℝ}
    (hf : LipschitzWith K f) : ∀ᵐ x ∂gaussian d, DifferentiableAt ℝ f x :=
  (gaussian_abs_cont d).ae_le hf.ae_differentiableAt

namespace Interpolation
variable {d : ℕ}
abbrev Pair (d : ℕ) := Space d × Space d
abbrev pairLaw (d : ℕ) := (gaussian d).prod (gaussian d)

def arc (t : ℝ) (z : Pair d) := Real.cos t • z.1 + Real.sin t • z.2
def velocity (t : ℝ) (z : Pair d) := -Real.sin t • z.1 + Real.cos t • z.2

@[fun_prop] theorem arc_continuous (t : ℝ) : Continuous (arc (d := d) t) := by
  unfold arc
  fun_prop

@[fun_prop] theorem velocity_continuous (t : ℝ) : Continuous (velocity (d := d) t) := by
  unfold velocity
  fun_prop

theorem rotation_law (t : ℝ) :
    MeasurePreserving (fun z : Pair d => (arc t z, velocity t z)) (pairLaw d) (pairLaw d) :=
  ⟨((arc_continuous t).measurable.prodMk (velocity_continuous t).measurable),
    IsGaussian.map_rotation_eq_self integral_id_stdGaussian t⟩

theorem arc_law (t : ℝ) :
    MeasurePreserving (arc t) (pairLaw d) (gaussian d) :=
  measurePreserving_fst.comp (rotation_law t)

theorem integral_rotation (t : ℝ) {F : Pair d → ℝ} (hF : Measurable F) :
    (∫ z, F (arc t z, velocity t z) ∂pairLaw d) = ∫ z, F z ∂pairLaw d := by
  have hm := (rotation_law (d := d) t)
  exact (integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq])

theorem integral_arc (t : ℝ) {F : Space d → ℝ} (hF : Measurable F) :
    (∫ z, F (arc t z) ∂pairLaw d) = ∫ z, F z ∂gaussian d := by
  have hm := (arc_law (d := d) t)
  exact (integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq])

theorem arc_inverse (t : ℝ) (z : Pair d) : arc (-t) (arc t z, velocity t z) = z.1 := by
  simp only [arc, velocity, Real.cos_neg, Real.sin_neg, smul_add, smul_smul]
  have he := Real.sin_sq_add_cos_sq t
  linear_combination (norm := module) he • z.1

theorem arc_deriv (t : ℝ) (z : Pair d) :
    HasDerivAt (fun u => arc u z) (velocity t z) t :=
  ((Real.hasDerivAt_cos t).smul_const z.1).add ((Real.hasDerivAt_sin t).smul_const z.2)

theorem velocity_deriv (t : ℝ) (z : Pair d) :
    HasDerivAt (fun u => velocity u z) (-arc t z) t := by
  simpa [arc, velocity, neg_add, add_comm, Pi.add_def] using
    (((Real.hasDerivAt_sin t).neg.smul_const z.1).add ((Real.hasDerivAt_cos t).smul_const z.2))

/-- Gaussian linear functionals have exactly their squared operator norm as second moment. -/
theorem functional_second (ℓ : StrongDual ℝ (Space d)) :
    (∫ z, (ℓ z)^2 ∂gaussian d) = ‖ℓ‖^2 := by
  have he := variance_eq_integral (μ := gaussian d) ℓ.continuous.aemeasurable
  rw [variance_dual_stdGaussian, integral_strongDual_stdGaussian] at he
  simpa only [sub_zero] using he.symm

theorem functional_cross (J K : StrongDual ℝ (Space d)) :
    (∫ z, J z * K z ∂gaussian d) ≤ ‖J‖ * ‖K‖ := by
  have hJ := IsGaussian.memLp_dual (gaussian d) J 2 (by norm_num)
  have hK := IsGaussian.memLp_dual (gaussian d) K 2 (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := gaussian d)
    (f := fun z => |J z|) (g := fun z => |K z|) Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    (by simpa using hJ.norm) (by simpa using hK.norm)
  refine (integral_mono (hJ.integrable_mul hK) (hJ.abs.integrable_mul hK.abs)
    (fun z => (le_abs_self _).trans_eq (abs_mul _ _))).trans ?_
  have hs (x : ℝ) (hx : 0 ≤ x) : (x^2)^((2:ℝ)⁻¹) = x := by
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hx]
  simpa [Real.rpow_two, functional_second, hs _ (norm_nonneg _)] using h

end Interpolation
end GaussianTilts
