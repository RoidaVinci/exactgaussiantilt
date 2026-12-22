module

public import GaussianTilts.HardRegular
public import GaussianTilts.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

open scoped NNReal
open Transport

def variance (r : ℝ) : ℝ≥0 := ((1+2*beta*r^2)⁻¹).toNNReal
def shift (r : ℝ) := 2*beta*r*offset/(1+2*beta*r^2)

theorem variance_val (r : ℝ) : (variance r:ℝ) = (1+2*beta*r^2)⁻¹ := by
  have hb := beta_pos
  rw [variance,Real.coe_toNNReal _ (by positivity)]

theorem variance_ne (r : ℝ) : variance r ≠ 0 := by
  intro h
  have he := variance_val r
  rw [h,NNReal.coe_zero] at he
  have hb := beta_pos
  exact (show 0 < (1+2*beta*r^2)⁻¹ by positivity).ne he

theorem complete_sq (r z : ℝ) :
    -(z^2)/2 + -beta*(r*z-offset)^2 = -(9*π/2)/(1+2*beta*r^2) +
      -((z-shift r)^2)/(2*(1+2*beta*r^2)⁻¹) := by
  have hb := beta_pos
  rw [← offset_sq,shift]
  field_simp
  ring

theorem bump_density (r z : ℝ) :
    gaussianPDFReal 0 1 z * bump (r*z-offset) =
      (amplitude * exp (-(9*π/2)/(1+2*beta*r^2)) / √(1+2*beta*r^2)) *
        gaussianPDFReal (shift r) (variance r) z := by
  have hb := beta_pos
  simp only [gaussianPDFReal,bump,sub_zero,NNReal.coe_one,mul_one,variance_val,
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*π), Real.sqrt_inv]
  have h := congrArg Real.exp (complete_sq r z)
  rw [exp_add,exp_add] at h
  have rearrange (X Y W Z A B C : ℝ) (he : X*Y = W*Z) (hb' : B ≠ 0) (hc' : C ≠ 0) :
      B⁻¹ * X * (A * Y) = A * W / C * ((B * C⁻¹)⁻¹ * Z) := by
    field_simp
    linear_combination A * he
  exact rearrange _ _ _ _ _ _ _ h (by positivity) (by positivity)

theorem bump_average (r : ℝ) :
    (∫ z, bump (r*z-offset) ∂seedLaw) = normal (r^2) - 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,normal,add_sub_cancel_left]
  simp_rw [smul_eq_mul,bump_density]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ (variance_ne r),mul_one]

theorem bump_averaged {m : ℕ} {v : E m} (hv : hidden v) :
    (∫ u, bump (⟪v,u⟫-offset) ∂gaussian m) = normal (‖v‖^2) - 1 := by
  have hn : ‖v‖ ≠ 0 := fun h => by
    have ht := hv.1
    rw [h] at ht
    norm_num at ht
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    unfold e; rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  have eq : ∀ u, ⟪v,u⟫ = ‖v‖ * project e u := by
    intro u
    rw [project,show e = ‖v‖⁻¹ • v from rfl,real_inner_smul_left,
      ← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hm : Measurable (fun z => bump (‖v‖*z-offset)) := by unfold bump; fun_prop
  simp_rw [eq]
  exact (project_integral he hm).trans (bump_average _)

end GaussianTilts.Paper.Hard
