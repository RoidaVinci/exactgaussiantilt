module

public import GaussianTilts.BalancedDerivative
public import GaussianTilts.Additional

@[expose] public section

/-! Applying the Gaussian logarithmic Sobolev inequality to each
likelihood, then averaging, bounds the entropy by the residual variance. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

def energy (n : ℕ) (l : ℝ) := ∫ x, uncertainty n l x ∂stdGaussian (E (2*n))
def entropy (ε : Word n) (l : ℝ) :=
  ∫ x, likelihood ε l x * log (likelihood ε l x) ∂stdGaussian (E (2*n))
def fisher (ε : Word n) (l : ℝ) (x : E (2*n)) :=
  likelihood ε l x * ‖fderiv ℝ (fun z => log (likelihood ε l z)) x‖^2

theorem energy_nonneg (hn : 0 < n) (l : ℝ) : 0 ≤ energy n l :=
  integral_nonneg (uncertainty_nonneg hn l)

theorem gap_norm (hn : 0 < n) (ε : Word n) (l : ℝ) (x : E (2*n)) :
    ‖direction ε - centre n l x‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by rw [direction_norm hn]; linarith [centre_norm hn l x])

theorem fisher_eq (ε : Word n) (l : ℝ) (x : E (2*n)) :
    fisher ε l x = l^2 * (likelihood ε l x * ‖direction ε - centre n l x‖^2) := by
  rw [fisher,gradient_sq,mul_left_comm]

theorem fisher_integrable (hn : 0 < n) (ε : Word n) (l : ℝ) :
    Integrable (fisher ε l) (stdGaussian (E (2*n))) := by
  have hc := centre_continuous hn l
  have hl := (likelihood_lip hn ε l).continuous
  simp_rw [funext (fisher_eq ε l)]
  refine ((likelihood_integrable hn ε l).mul_const (2^2 : ℝ) |>.const_mul (l^2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
  have hp := (likelihood_pos ε l x).le
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (gap_norm hn ε l x) 2) hp)
    (sq_nonneg _)

theorem fisher_mean (hn : 0 < n) (l : ℝ) (x : E (2*n)) :
    (𝔼 ε, fisher ε l x) = l^2 * uncertainty n l x := by
  simp only [fisher_eq,← mul_expect,spread_mean hn]

theorem entropy_energy (ls : Gross) (hn : 0 < n) (ε : Word n) (l : ℝ) :
    2 * entropy ε l ≤ l^2 * energy n l := by
  have hδ (δ : Word n) : 2 * entropy δ l ≤ ∫ x, fisher δ l x ∂stdGaussian (E (2*n)) :=
    ls _ _ _ (likelihood_pos δ l)
      (fun x => (likelihood_hasFDerivAt δ l x).differentiableAt)
      (likelihood_lip hn δ l) (likelihood_mass hn δ l)
      (likelihood_log_integrable hn δ l) (fisher_integrable hn δ l)
  have he : entropy ε l = 𝔼 δ, entropy δ l :=
    integral_uniform hn ε l (g := fun u => u * log u) (by fun_prop)
  rw [he,mul_expect]
  refine (expect_le_expect (fun δ _ => hδ δ)).trans_eq ?_
  rw [← integral_expect (fun δ => fisher_integrable hn δ l)]
  simp_rw [fisher_mean hn]
  exact integral_const_mul _ _

end GaussianTilts.Paper.Balanced
