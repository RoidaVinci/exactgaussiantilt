module

public import GaussianTilts.BalancedUpper

@[expose] public section

/-! Entropic bound for the shift of the transport's mean. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

theorem young_gaussian {w : ℝ} (hw : 0 < w) (t m : ℝ) :
    m * (w*t) - w * log w + (1 - m^2/2) * w ≤ Miss.likelihood m t := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (m*t-m^2/2-log w)) hw.le
  rw [Real.exp_sub,exp_log hw,div_mul_cancel₀ _ hw.ne'] at h
  unfold Miss.likelihood
  linarith

namespace Profile

variable {n : ℕ} {ε : Word n} {l : ℝ} (p : Profile ε l)

theorem entropy_integrable (hn : 0 < n) :
    Integrable (fun x => p.w x * log (p.w x)) seedLaw := by
  have hm : Measurable (fun x => x * log x) := by fun_prop
  have h : Integrable (fun x => x * log x) (seedLaw.map p.w) := by
    rw [show seedLaw.map p.w = _ from p.law,integrable_map_measure hm.aestronglyMeasurable
      (likelihood_lip hn ε l).continuous.aemeasurable]
    exact likelihood_log_integrable hn ε l
  exact (integrable_map_measure hm.aestronglyMeasurable p.continuous.aemeasurable).mp h

theorem mean_entropy (hn : 0 < n) : (∫ x, p.T x ∂seedLaw)^2 ≤ 2 * entropy ε l := by
  let m := ∫ x, p.T x ∂seedLaw
  have h₁ : Integrable (fun x => m * (p.w x*x)) seedLaw :=
    (p.integrable_product hn IsGaussian.integrable_id).const_mul _
  have h₂ := p.entropy_integrable hn
  have h₃ := (p.integrable hn).const_mul (1 - m^2/2)
  have h : (∫ x, m * (p.w x*x) - p.w x * log (p.w x) + (1 - m^2/2) * p.w x ∂seedLaw)
      ≤ ∫ x, Miss.likelihood m x ∂seedLaw :=
    integral_mono ((h₁.sub' h₂).add h₃) (Miss.like_int m) fun x => young_gaussian (p.pos _) x m
  have he : (∫ x, p.w x * log (p.w x) ∂seedLaw) = entropy ε l :=
    p.integral_law hn (f := fun y => y * log y) (by fun_prop)
  have ht : (∫ x, p.w x*x ∂seedLaw) = m := (p.transfer measurable_id).symm
  rw [integral_add (h₁.sub' h₂) h₃,integral_sub h₁ h₂,integral_const_mul,
    integral_const_mul,he,ht,p.mass hn,Miss.like_mean] at h
  change m^2 ≤ _
  linarith

theorem mean_drift (ls : Gross) (hn : 0 < n) (hl : 0 ≤ l) :
    (∫ x, p.T x ∂seedLaw) ≤ drift n l :=
  le_of_sq_le_sq ((p.mean_entropy hn).trans (entropy_drift ls hn ε l)) (drift_nonneg _ hl)

end Profile

end GaussianTilts.Paper.Balanced
