module

public import GaussianTilts.PoolResidualTree
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

/-! Integrate the tangent exponential majorant of the Gaussian density
only where the positive part is active, retaining the difference of the
two exponential integrals. -/

variable {a D c : ℝ}

def tangent (a D z x : ℝ) :=
  exp ((a*D)^2/2-z+(1-a)*D*x) - exp ((a*D)^2/2+4.25+(-a)*D*x)

def tail (a D : ℝ) :=
  0.399 * (exp ((a*D)^2/2 + (1-a)*4.25)/(D*a*(a-1)))

theorem affine_int (u v c : ℝ) (hv : v < 0) :
    IntegrableOn (fun t => exp (u+v*t)) (Ioi c) volume ∧
      (∫ t in Ioi c, exp (u+v*t)) = -exp (u+v*c)/v := by
  simp_rw [exp_add]
  exact ⟨(integrableOn_exp_mul_Ioi hv c).const_mul _,by
    rw [integral_const_mul,integral_exp_mul_Ioi hv]; ring⟩

theorem tangent_int (ha : 1 < a) (hD : 0 < D) (z : ℝ) :
    IntegrableOn (tangent a D z) (Ioi ((4.25+z)/D)) volume ∧
      (∫ t in Ioi ((4.25+z)/D), tangent a D z t) =
        exp ((a*D)^2/2 + (1-a)*4.25 - a*z) / (D*a*(a-1)) := by
  have ha' := zero_lt_one.trans ha
  have hb := sub_pos.mpr ha
  obtain ⟨h1,h1'⟩ := affine_int ((a*D)^2/2-z) ((1-a)*D) ((4.25+z)/D)
    (mul_neg_of_neg_of_pos (sub_neg.mpr ha) hD)
  obtain ⟨h2,h2'⟩ := affine_int ((a*D)^2/2+4.25) ((-a)*D) ((4.25+z)/D)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ha') hD)
  refine ⟨h1.sub h2,?_⟩
  unfold tangent
  rw [integral_sub h1 h2,h1',h2',
    show (a*D)^2/2-z+(1-a)*D*((4.25+z)/D) =
      (a*D)^2/2 + (1-a)*4.25 - a*z by field_simp; ring,
    show (a*D)^2/2+4.25+(-a)*D*((4.25+z)/D) =
      (a*D)^2/2 + (1-a)*4.25 - a*z by field_simp; ring,
    show 1-a = -(a-1) by ring]
  field_simp
  ring

theorem tangent_eq (a D z x : ℝ) :
    tangent a D z x = exp ((a*D)^2/2-a*D*x)*(exp (D*x-z)-exp 4.25) := by
  rw [tangent,mul_sub,← exp_add,← exp_add]
  congr 2 <;> ring

theorem tangent_nonneg (hD : 0 < D) (a z : ℝ) {x : ℝ} (hx : (4.25+z)/D < x) :
    0 ≤ tangent a D z x := by
  rw [tangent_eq]
  exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr
    (exp_le_exp.mpr (by linarith [(div_lt_iff₀ hD).mp hx])))

theorem tangent_le (hD : 0 < D) (a z x : ℝ) :
    ENNReal.ofReal (Miss.pdf x) * payoff (D*x-z) ≤
      (Ioi ((4.25+z)/D)).indicator (fun t => ENNReal.ofReal (0.399*tangent a D z t)) x := by
  by_cases hx : (4.25+z)/D < x
  · have h : 4.25 ≤ D*x-z := by linarith [(div_lt_iff₀ hD).mp hx]
    have h' := sub_nonneg.mpr (exp_le_exp.mpr h)
    have he : Miss.pdf x ≤ 0.399 * exp ((a*D)^2/2-a*D*x) :=
      mul_le_mul pdf_zero_upper (exp_le_exp.mpr (by nlinarith [sq_nonneg (x-a*D)]))
        (exp_pos _).le (by norm_num)
    rw [indicator_of_mem (mem_Ioi.mpr hx),payoff,max_eq_left h',
      ← ENNReal.ofReal_mul (Miss.pdf_pos _).le,tangent_eq,← mul_assoc]
    exact ENNReal.ofReal_mono (mul_le_mul_of_nonneg_right he h')
  · have h : D*x-z ≤ 4.25 := by linarith [(le_div_iff₀ hD).mp (le_of_not_gt hx)]
    rw [payoff,max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr h)),ENNReal.ofReal_zero,mul_zero]
    exact bot_le

theorem tail_bound (ha : 1 < a) (hD : 0 < D) (z : ℝ) :
    (∫⁻ x, payoff (D*x-z) ∂seedLaw) ≤
      ENNReal.ofReal (tail a D) * ENNReal.ofReal (exp (-a*z)) := by
  obtain ⟨hi,he⟩ := tangent_int ha hD z
  have hn : 0 ≤ᵐ[volume.restrict (Ioi ((4.25+z)/D))] (fun t => 0.399*tangent a D z t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h =>
      mul_nonneg (by norm_num) (tangent_nonneg hD a z h)
  rw [density (fun x => payoff (D*x-z)) (payoff_m.comp ((measurable_const.mul measurable_id').sub_const _))]
  refine (lintegral_mono (tangent_le hD a z)).trans_eq ?_
  have ha' := zero_lt_one.trans ha
  have hb := sub_pos.mpr ha
  rw [lintegral_indicator measurableSet_Ioi,← ofReal_integral_eq_lintegral_ofReal
    (hi.const_mul _) hn,integral_const_mul,he,tail,← ENNReal.ofReal_mul (by positivity),
    mul_assoc 0.399,div_mul_eq_mul_div,← exp_add,neg_mul,sub_eq_add_neg _ (a*z)]

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
