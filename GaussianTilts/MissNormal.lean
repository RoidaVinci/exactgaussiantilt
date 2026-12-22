module

public import GaussianTilts.Mills
public import GaussianTilts.IntegrationByParts
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Interpolation

/-! Gaussian density and distribution function calculations. -/

def pdf (x : ℝ) : ℝ := (√(2*π))⁻¹ * Real.exp (-x^2/2)

theorem pdf_eq : pdf = gaussianPDFReal 0 1 := by
  ext x
  simp [pdf,gaussianPDFReal]

theorem normal_bound : (√(2*π))⁻¹ ≤ 1 := by
  rw [← one_div]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])

theorem pdf_pos (x : ℝ) : 0 < pdf x := by unfold pdf; positivity

theorem pdf_le (x : ℝ) : pdf x ≤ 1 := by
  unfold pdf
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans normal_bound

theorem pdf_weight (x : ℝ) : |x| * pdf x ≤ 1 := by
  unfold pdf
  have he : |x| ≤ Real.exp (x^2/2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (|x|-1),sq_abs x]
  rw [mul_left_comm, neg_div, Real.exp_neg,← div_eq_mul_inv]
  exact (mul_le_of_le_one_right (by positivity)
    (div_le_one_of_le₀ he (Real.exp_pos _).le)).trans normal_bound

theorem pdf_deriv (x : ℝ) : HasDerivAt pdf (-x * pdf x) x := by
  have h := (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul (√(2*π))⁻¹
  unfold pdf
  convert h using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

@[fun_prop] theorem pdf_continuous : Continuous pdf :=
  continuous_iff_continuousAt.mpr fun x => (pdf_deriv x).continuousAt

theorem Phi_le (x : ℝ) : Phi x ≤ 1 := by
  linarith [tail_eq x,tail_pos x]

theorem tail_le (x : ℝ) : tail x ≤ 1 := by
  linarith [tail_eq x,Phi_pos x]

theorem Phi_deriv (x : ℝ) : HasDerivAt Phi (pdf x) x := by
  have hi : Integrable pdf := by rw [pdf_eq]; exact integrable_gaussianPDFReal _ _
  have he : Phi = fun u => (∫ z in (0:ℝ)..u, pdf z) + Phi 0 := by
    ext u
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, pdf_eq,
      Phi,Phi,seedLaw,gaussian_real_density,gaussian_real_density]
    ring
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right
    (pdf_continuous.intervalIntegrable _ _)
    pdf_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    pdf_continuous.continuousAt).add_const _

@[fun_prop] theorem Phi_continuous : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (Phi_deriv x).continuousAt

theorem pdf_lip : LipschitzWith 1 pdf := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (pdf_deriv x).differentiableAt) fun x => ?_
  rw [(pdf_deriv x).deriv,← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_pos (pdf_pos x),NNReal.coe_one]
  exact pdf_weight x

theorem Phi_lip : LipschitzWith 1 Phi := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (Phi_deriv x).differentiableAt) fun x => ?_
  rw [(Phi_deriv x).deriv,← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,
    abs_of_pos (pdf_pos x),NNReal.coe_one]
  exact pdf_le x

variable {d : ℕ}

theorem cross_identity (L : StrongDual ℝ (Space d)) (v : Space d) :
    (∫ y, L y * project v y ∂gaussian d) = L v := by
  obtain ⟨w,rfl⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective L
  have h := covarianceBilin_apply (μ := gaussian d) IsGaussian.memLp_two_id w v
  rw [gaussian,covarianceBilin_stdGaussian,
    show (∫ x, id x ∂stdGaussian (Space d)) = 0 from integral_id_stdGaussian] at h
  simp only [sub_zero] at h
  exact h.symm

/-- Gaussian integration by parts in a fixed direction. -/
theorem ibp_line (H : Test d) (v : Space d) (D : Space d → ℝ)
    (hD : ∀ x, HasDerivAt (fun t : ℝ => H (x + t • v)) (D x) 0) :
    (∫ x, H x * project v x ∂gaussian d) = ∫ x, D x ∂gaussian d := by
  refine (ibp H (InnerProductSpace.toDual ℝ (Space d) v)).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [H.diff] with x hx
  refine (cross_identity _ v).trans ?_
  have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hd := (show DifferentiableAt ℝ H.f (x + (0:ℝ) • v) by simpa using hx).hasFDerivAt
    |>.comp_hasDerivAt 0 hp
  simpa using hd.unique (hD x)

end GaussianTilts.Miss
