module

public import GaussianTilts.PoolResidualShift

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

theorem pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a^2+b^2=1)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∫⁻ y, F x y ∂seedLaw ∂seedLaw) =
      ∫⁻ x, ∫⁻ y, F (a*x+b*y) (-b*x+a*y) ∂seedLaw ∂seedLaw := by
  have hu : MeasurePreserving (ContinuousLinearMap.rotation (E:=ℝ) (arccos a))
      (seedLaw.prod seedLaw) (seedLaw.prod seedLaw) :=
    ⟨(ContinuousLinearMap.rotation (E:=ℝ) (arccos a)).continuous.measurable,
      IsGaussian.map_rotation_eq_self integral_id_gaussianReal _⟩
  have hc : cos (arccos a) = a := cos_arccos (by linarith) (by nlinarith [sq_nonneg b])
  have hs : sin (arccos a) = b := by
    rw [sin_arccos, show 1-a^2=b^2 by linarith,Real.sqrt_sq hb]
  have hm : Measurable ((Function.uncurry F) ∘ ContinuousLinearMap.rotation
    (E:=ℝ) (arccos a)) := hF.comp hu.measurable
  erw [← lintegral_prod _ hF.aemeasurable,← hu.lintegral_comp hF]
  exact (lintegral_prod _ hm.aemeasurable).trans (by
    simp only [Function.comp_apply,Function.uncurry,
      ContinuousLinearMap.rotation_apply,hc,hs,smul_eq_mul])

theorem rotate {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∫⁻ y, F x y ∂seedLaw ∂seedLaw) =
      ∫⁻ x, ∫⁻ y, F ((x+y)/√2) ((y-x)/√2) ∂seedLaw ∂seedLaw := by
  rw [pair (a:=(√2)⁻¹) (b:=(√2)⁻¹) (by positivity) (by positivity)
    (by rw [inv_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num) hF]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  congr 1 <;> ring

def join (u v : ℝ) := log ((exp u + exp v)/2)

theorem join_m : Measurable (Function.uncurry join) :=
  ((measurable_fst.exp.add measurable_snd.exp).div_const _).log

theorem join_eq (x y : ℝ) :
    join x y = (x+y)/2 + log (cosh ((x-y)/2)) := by
  have he : (exp x + exp y)/2 = exp ((x+y)/2) * cosh ((x-y)/2) := by
    rw [cosh_eq,mul_div_assoc',mul_add,← exp_add,← exp_add]
    rw [show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2+-((x-y)/2)=y by ring]
  rw [join,he,log_mul (exp_pos _).ne' (cosh_pos _).ne',log_exp]

theorem split_join (s u v x y : ℝ) :
    join (u+((x+y)/√2)/√s) (v+((y-x)/√2)/√s) =
      (u+v)/2 + log (cosh ((u-v)/2+x/√(2*s))) + y/√(2*s) := by
  rw [join_eq,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show ((u+(x+y)/√2/√s) + (v+(y-x)/√2/√s))/2 =
    (u+v)/2 + y/(√2*√s) by ring,
      show ((u+(x+y)/√2/√s) - (v+(y-x)/√2/√s))/2 =
    (u-v)/2 + x/(√2*√s) by ring]
  ring

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
