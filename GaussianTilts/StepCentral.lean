module

public import GaussianTilts.StepQuadratic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}

def centralConst := 2 * (Real.exp 2)^2 * invConst * varianceConst + 2 * squareConst

theorem centralConst_pos : 0 < centralConst := by
  have := varianceConst_pos
  have := invConst_pos
  have := squareConst_pos
  unfold centralConst
  positivity

namespace Sensor
variable (p : Sensor d Ω)

theorem discrepancy_bound (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) :
    Integrable (p.discrepancy g) (batchLaw d μ m) ∧
    (∫ t, p.discrepancy g t ∂batchLaw d μ m) ≤ centralConst/n^2 := by
  have hs := square hg hn h
  have hm₁ : Measurable (p.err g) :=
    (hg.meas.comp measurable_fst).neg.exp.mul
      ((p.A_meas.sub (hg.meas.comp measurable_fst).exp).pow_const _)
  have hi : Integrable (fun t => p.err g (t none)) (batchLaw d μ m) :=
    ((first_law d μ m).integrable_comp hm₁.aestronglyMeasurable).mpr hs.1
  have h₁ := (p.avgErr_int hg μ m).const_mul (2*(Real.exp 2)^2)
  have h₂ := hi.const_mul 2
  have hm₂ : Measurable (p.discrepancy (m:=m) g) :=
    (hg.meas.comp (measurable_pi_apply none).fst).neg.exp.mul
      ((p.R_meas.sub (hg.meas.comp (measurable_pi_apply none).fst).exp).pow_const _)
  have hi' := (h₁.add h₂).mono_nonneg hm₂.aestronglyMeasurable
    (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Eventually.of_forall (p.discrepancy_le g))
  refine ⟨hi', (integral_mono hi' (h₁.add h₂) (p.discrepancy_le g)).trans ?_⟩
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul,
    Allocation.reindex_integral (first_law d μ m) hm₁]
  have h₃ : squareConst/n^4 ≤ squareConst/n^2 :=
    div_le_div_of_nonneg_left squareConst_pos.le (by have := hg.pos; positivity)
      (pow_le_pow_right₀ hg.hn (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_left (p.avgErr_bound hg hn h hm) (by positivity))
    (mul_le_mul_of_nonneg_left (hs.2.trans h₃) (by norm_num))).trans_eq ?_
  unfold centralConst
  ring

def weighted (g : Space d → ℝ) (t : Batch d Ω m) := Real.exp (-g (t none).1) * (p.R t)^2

theorem weighted_eq (g : Space d → ℝ) (t : Batch d Ω m) :
    p.weighted g t = p.discrepancy g t + 2*p.R t - Real.exp (g (t none).1) := by
  unfold weighted discrepancy
  rw [Real.exp_neg]
  field_simp
  ring

/-- The linear term in the expansion around exp(g) cancels by the exact
central swap identity. A direct second-moment envelope would lose a fixed
factor at each successive step. -/
theorem central_bound (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) :
    Integrable (p.weighted g) (batchLaw d μ m) ∧
    (∫ t, p.weighted g t ∂batchLaw d μ m) ≤ 1 + centralConst/n^2 := by
  have h₁ := p.discrepancy_bound hg hn h hm
  have h₂ := (p.R_integrable (batchLaw d μ m)).const_mul 2
  have h₃ := lift_first hg.int μ m
  rw [show p.weighted (m:=m) g = (fun t =>
    p.discrepancy g t + 2*p.R t - Real.exp (g (t none).1)) from funext (p.weighted_eq g)]
  have hi : Integrable (fun t => p.discrepancy g t + 2*p.R t) (batchLaw d μ m) :=
    h₁.1.add h₂
  refine ⟨hi.sub h₃.1, ?_⟩
  rw [integral_sub hi h₃.1,integral_add h₁.1 h₂,integral_const_mul,
    p.R_mean,h₃.2,hg.normalized]
  linarith [h₁.2]

end Sensor
end Step
end GaussianTilts
