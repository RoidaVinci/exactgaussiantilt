module

public import GaussianTilts.PoolEntryCost
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Weights

variable {d : ℕ} {f : E d → ℝ}
abbrev anchors (d : ℕ) := Measure.pi (fun _ : Fin 16 => gaussian d)

def den (f : E d → ℝ) (y : Arc.Anchors d) := 𝔼 i, exp (f (y i))

theorem den_pos (f : E d → ℝ) (y : Arc.Anchors d) : 0 < den f y := by
  rw [den,Fintype.expect_eq_sum_div_card]
  exact div_pos (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty) (by simp)

theorem den_m (hf : Measurable f) : Measurable (den f) :=
  Allocation.expect_measurable (f := fun (y : Arc.Anchors d) i => exp (f (y i)))
    (fun i => hf.exp.comp (measurable_pi_apply i))

theorem den_integrable (hf : IsInput 1 f) : Integrable (den f) (anchors d) :=
  Allocation.integrable_expect (f := fun i (y : Arc.Anchors d) => exp (f (y i)))
    (fun i => integrable_comp_eval (μ := fun _ : Fin 16 => gaussian d) (i := i) hf.integrable_exp)

theorem den_mean (hf : IsInput 1 f) : ∫ y, den f y ∂anchors d = Z f := by
  unfold den
  rw [Allocation.integral_expect (f := fun i (y : Arc.Anchors d) => exp (f (y i)))]
  · refine Eq.trans ?_ (Fintype.expect_const (ι := Fin 16) (Z f))
    exact Finset.expect_congr rfl fun i _ =>
      integral_comp_eval (μ := fun _ : Fin 16 => gaussian d)
        (i := i) hf.integrable_exp.aestronglyMeasurable
  · exact fun i => integrable_comp_eval (μ := fun _ : Fin 16 => gaussian d)
      (i := i) hf.integrable_exp

def mass (f : E d → ℝ) :=
  ∫⁻ y, ENNReal.ofReal (Z f / den f y) ∂anchors d

theorem mass_ge (hf : IsInput 1 f) : 1 ≤ mass f := by
  have hz : 0 < Z f := integral_exp_pos hf.integrable_exp
  have he : ∫⁻ y, ENNReal.ofReal (den f y / Z f) ∂anchors d = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((den_integrable hf).div_const (Z f))
      (Eventually.of_forall fun y => (div_pos (den_pos f y) hz).le),
      integral_div,den_mean hf,div_self hz.ne',ENNReal.ofReal_one]
  apply ENNReal.le_of_add_le_add_left (a:=1) ENNReal.one_ne_top
  conv_rhs => lhs; rw [← he]
  rw [mass,← lintegral_add_left ((den_m hf.measurable).div_const _).ennreal_ofReal]
  calc
    _ = ∫⁻ _ : Arc.Anchors d, ENNReal.ofReal (1 + 1) ∂anchors d := by simp [ENNReal.ofReal_add zero_le_one zero_le_one]
    _ ≤ _ := by
      refine lintegral_mono fun y => ?_
      have hy := den_pos f y
      rw [← ENNReal.ofReal_add (div_pos hy hz).le (div_pos hz hy).le]
      apply ENNReal.ofReal_le_ofReal
      field_simp
      nlinarith [sq_nonneg (Z f - den f y)]

theorem factor (hf : IsInput 1 f) (z : Pool d) :
    exp (H f z) = exp (f z.1) / Z f * (Z f / den f z.2) := by
  have hz : 0 < Z f := integral_exp_pos hf.integrable_exp
  change exp (f z.1 - log (den f z.2)) = _
  rw [exp_sub,exp_log (den_pos _ _)]
  field_simp

theorem total (hf : IsInput 1 f) {ψ : E d → ℝ≥0∞} (hψ : Measurable ψ) :
    Leave.immediate f ψ + (∫⁻ z, ENNReal.ofReal (residual f z)*ψ z.1 ∂poolLaw d) =
      mass f * ∫⁻ x, ψ x ∂target f := by
  have hz : 0 < Z f := integral_exp_pos hf.integrable_exp
  have h₁ : Measurable (fun x => ENNReal.ofReal (exp (f x)/Z f)) :=
    (hf.measurable.exp.div_const _).ennreal_ofReal
  have h₂ : Measurable (fun y => ENNReal.ofReal (Z f/den f y)) :=
    (measurable_const.div (den_m hf.measurable)).ennreal_ofReal
  have hm : Measurable (fun z => ENNReal.ofReal (Leave.low f z) * ψ z.1) :=
    (Leave.low_m hf.measurable).ennreal_ofReal.mul (hψ.comp measurable_fst)
  erw [Leave.immediate,← lintegral_add_left hm,
    target,Measure.tilted,lintegral_withDensity_eq_lintegral_mul _ h₁ hψ,
    mul_comm,mass,← lintegral_prod_mul (h₁.mul hψ).aemeasurable h₂.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hlo : 0 < Leave.low f z := lt_min (exp_pos _) Leave.limit_pos
  have hres : 0 ≤ residual f z := le_max_right _ _
  have he : Leave.low f z + residual f z = exp (H f z) := by
    unfold Leave.low Leave.limit residual
    rcases le_total (exp (H f z)) (exp 4.25) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
  rw [← add_mul,← ENNReal.ofReal_add hlo.le hres,he,factor hf,
    ENNReal.ofReal_mul (div_pos (exp_pos _) hz).le,Pi.mul_apply,mul_right_comm]

end Weights

end GaussianTilts.Paper.Balanced.Wrapper
