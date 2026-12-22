module

public import GaussianTilts.StepVariance

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}

theorem sq_split (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith [sq_nonneg (x-y)]

namespace Sensor
variable (p : Sensor d Ω)

theorem avg_mem (P : Measure (Batch d Ω m)) [IsFiniteMeasure P] :
    MemLp p.avg 2 P := MemLp.of_bound p.avg_meas.aestronglyMeasurable (Real.exp 1)
  (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_pos (p.avg_pos _)]
    exact p.avg_upper _)

theorem avg_attach_mem (z : Slot d Ω) (P : Measure (Rest d Ω m)) [IsFiniteMeasure P] :
    MemLp (fun t => p.avg (attach z t)) 2 P :=
  MemLp.of_bound (p.avg_meas.comp (attach_meas.comp
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable (Real.exp 1)
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_pos (p.avg_pos _)]
      exact p.avg_upper _)

theorem avg_sq_bound (t : Batch d Ω m) :
    (p.avg t - 1)^2 ≤ (Real.exp 1 + 1)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [p.avg_pos t,Real.exp_pos 1], by linarith [p.avg_upper t]⟩) 2

theorem R_sub_A (t : Batch d Ω m) :
    (p.R t - p.A (t none))^2 ≤ (Real.exp 2)^2 * (p.avg t - 1)^2 := by
  have he : p.R t * p.avg t = p.A (t none) := div_mul_cancel₀ _ (p.avg_pos _).ne'
  calc
    _ = (p.R t)^2 * (p.avg t-1)^2 := by
      rw [← mul_pow,mul_sub,he,mul_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (p.R_pos t).le (p.R_upper t) _) (sq_nonneg _)

variable {p}

/-- Only the nondistinguished slots contribute variance after conditioning
on the first slot. The conditional mean error includes its deterministic value. -/
theorem avg_variance (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (z : Slot d Ω) :
    (∫ t, (p.avg (attach z t) - 1)^2 ∂restLaw d μ m) ≤ varianceConst/n^2 := by
  let b := ∫ t, p.rest t ∂restLaw d μ m
  have h₁ : (p.A z + b - n^2)^2 ≤ meanConst^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (mean_centered hg hn h hm z) 2
  have hp : 0 < n^2 := by have := hg.pos; positivity
  have hle (t : Rest d Ω m) :
      (p.avg (attach z t) - 1)^2 ≤ (2*(p.rest t - b)^2 + 2*meanConst^2)/(n^2)^2 := by
    rw [p.avg_attach,hm,div_sub_one hp.ne',div_pow,
      show p.A z + p.rest t - n^2 = p.rest t - b + (p.A z + b - n^2) by ring]
    exact div_le_div_of_nonneg_right ((sq_split _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))) (sq_nonneg _)
  have hi : Integrable (fun t => (p.rest t - b)^2) (restLaw d μ m) :=
    ((p.rest_mem μ m).sub (memLp_const b)).integrable_sq
  have hj : Integrable (fun t => 2*(p.rest t - b)^2 + 2*meanConst^2) (restLaw d μ m) :=
    (hi.const_mul _).add (integrable_const _)
  have hk : Integrable (fun t => (p.avg (attach z t) - 1)^2) (restLaw d μ m) :=
    ((p.avg_attach_mem z _).sub (memLp_const 1)).integrable_sq
  refine (integral_mono hk (hj.div_const _) hle).trans ?_
  rw [integral_div,integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  have H := p.rest_variance μ m
  rw [show varianceConst/n^2 = varianceConst * n^2 / (n^2)^2 by field_simp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold varianceConst b
  nlinarith only [H,mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n^2 by linarith)
    (sq_nonneg (Real.exp 1)),mul_le_mul_of_nonneg_right
      (show 1 ≤ n^2 by nlinarith) (sq_nonneg meanConst)]

end Sensor
end Step
end GaussianTilts
