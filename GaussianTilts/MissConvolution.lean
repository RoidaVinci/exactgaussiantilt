module

public import GaussianTilts.MissNormal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

/-! A scalar Gaussian integral suffices even at singular pair correlations. -/

variable {s q : ℝ} {d : ℕ}

theorem scalar_complete (w a z : ℝ) (hs : 0 < s) (hq : q = s^2+2*a^2) :
    pdf z * Real.exp (-(w-a*z)^2/s^2) =
      Real.exp (-w^2/q) * pdf (√q/s * z + -(2*a*w)/(s*√q)) := by
  have hq' : 0 < q := by rw [hq]; positivity
  have hs' : 0 < √q := by positivity
  rw [pdf,pdf,mul_assoc,mul_left_comm (Real.exp _),← Real.exp_add,← Real.exp_add]
  congr 2
  rw [show √q/s * z + -(2*a*w)/(s*√q) = (q*z-2*a*w)/(s*√q) by
    field_simp; nlinarith [show √q ^ 2 * z = q * z by rw [Real.sq_sqrt hq'.le]],
    div_pow, mul_pow,Real.sq_sqrt hq'.le]
  field_simp
  rw [hq]
  ring

theorem scalar_gaussian (w a : ℝ) (hs : 0 < s) (hq : q = s^2+2*a^2) :
    (∫ z, Real.exp (-(w-a*z)^2/s^2) ∂seedLaw) =
      s / √q * Real.exp (-w^2/q) := by
  have hq' : 0 < q := by rw [hq]; positivity
  have hnorm : (∫ z, pdf z) = 1 := by
    rw [pdf_eq,integral_gaussianPDFReal_eq_one _ one_ne_zero]
  rw [seedLaw,integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul,← pdf_eq,scalar_complete w a _ hs hq]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => pdf (t + -(2*a*w)/(s*√q))),
    integral_add_right_eq_self,hnorm, smul_eq_mul,abs_of_pos (by positivity : 0 < (√q/s)⁻¹)]
  rw [inv_div,mul_one,mul_comm]

theorem projected_gaussian (w : ℝ) (y : Space d) (hs : 0 < s) (hq : q = s^2+2*‖y‖^2) :
    (∫ x, Real.exp (-(w-project y x)^2/s^2) ∂gaussian d) =
      s / √q * Real.exp (-w^2/q) := by
  by_cases hy : y = 0
  · subst y
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
      add_zero] at hq
    simp [project,hq,Real.sqrt_sq hs.le,hs.ne']
  let z := ‖y‖⁻¹ • y
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hp.ne'
  have he (x : Space d) : project y x = ‖y‖ * project z x := by
    unfold project z
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  simp_rw [he]
  exact (project_integral hz (g := fun t => Real.exp (-(w-‖y‖*t)^2/s^2)) (by fun_prop)).trans
    (scalar_gaussian w _ hs hq)

end GaussianTilts.Miss
