module

public import GaussianTilts.PoolResidualCosh
public import GaussianTilts.LocalExponential
public import GaussianTilts.BalancedMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

def rate := (4.75:ℝ)/16
def weight (s : ℝ) := (1+3*(rate*s))/(6*s)
def bound (s : ℝ) :=
  (√(1+rate))⁻¹ + rate/(12*s) * ((3+9*weight s)/(1+3*weight s)^2)

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem weight_pos {s : ℝ} (hs : 0 < s) : 0 < weight s := by
  have := rate_pos
  unfold weight
  positivity

theorem bound_pos {s : ℝ} (hs : 0 < s) : 0 < bound s := by
  have := rate_pos
  have := weight_pos hs
  unfold bound
  positivity

theorem petal {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    u^2/(1+c*u) ≤ (u^2+9*c*u)/(1+3*c)^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ c*u*(u-3)^2 := by positivity
  linarith

def envelope (s x : ℝ) := exp (-rate*x^2/2) +
  rate/(12*s) * ((x^4+9*weight s*x^2)/(1+3*weight s)^2)

theorem shape_scaled {s : ℝ} (hs : 0 < s) (x : ℝ) :
    shape (rate*s) (x/√s) ≤ envelope s x := by
  have he := shape_envelope (mul_pos rate_pos hs) (x/√s)
  rw [div_pow,sq_sqrt hs.le,show (x/√s)^4=(x^2/s)^2 by
      rw [show (4:ℕ) = 2*2 by rfl,pow_mul,div_pow,sq_sqrt hs.le],
    show -(rate*s)*(x^2/s)/2 = -rate*x^2/2 by field_simp] at he
  refine he.trans (add_le_add le_rfl ?_)
  have hl :
      rate*s*(x^2/s)^2/(12+2*(1+3*(rate*s))*(x^2/s)) =
      rate/(12*s) * ((x^2)^2/(1+weight s*x^2)) := by
    have := rate_pos
    unfold weight
    field_simp
    ring
  rw [hl,show x^4=(x^2)^2 by ring]
  exact mul_le_mul_of_nonneg_left (petal (sq_nonneg x) (weight_pos hs))
    (div_pos rate_pos (by positivity)).le

theorem envelope_integrable (s : ℝ) : Integrable (envelope s) seedLaw :=
  (Local.gaussian_square_integrable (show -rate < 1 by linarith [rate_pos])).add
    ((((Moments.int_pow 0 1 4).add
      ((Moments.int_pow 0 1 2).const_mul _)).div_const _).const_mul _)

theorem envelope_mean (s : ℝ) : (∫ x, envelope s x ∂seedLaw) = bound s := by
  have h₂ : (∫ x, x^2 ∂seedLaw) = 1 := by
    change Moments.M 0 1 (0+2) = 1
    rw [Moments.recursion,Moments.base]
    norm_num
  have h₄ : (∫ x, x^4 ∂seedLaw) = 3 := by
    change Moments.M 0 1 (2+2) = 3
    rw [Moments.recursion,show Moments.M 0 1 2 = 1 from h₂]
    norm_num
  have T : Integrable (fun x => x^4+9*weight s*x^2) seedLaw := (Moments.int_pow 0 1 4).add
    ((Moments.int_pow 0 1 2).const_mul (9*weight s))
  have hr : -rate < 1 := by linarith [rate_pos]
  unfold envelope
  rw [integral_add (Local.gaussian_square_integrable hr)
    ((T.div_const ((1+3*weight s)^2)).const_mul (rate/(12*s))),
    Local.gaussian_square_integral hr,sub_neg_eq_add,
    integral_const_mul,integral_div,integral_add (Moments.int_pow 0 1 4)
      ((Moments.int_pow 0 1 2).const_mul _),integral_const_mul,h₄,h₂,mul_one]
  rfl

theorem scalar_bound {s : ℝ} (hs : 0 < s) :
    (∫⁻ x, ENNReal.ofReal (shape (rate*s) (x/√s)) ∂seedLaw) ≤ ENNReal.ofReal (bound s) := by
  have h : 0 ≤ᵐ[seedLaw] envelope s :=
    Eventually.of_forall fun x => (shape_pos _ _).le.trans (shape_scaled hs x)
  rw [← envelope_mean,ofReal_integral_eq_lintegral_ofReal (envelope_integrable _) h]
  exact lintegral_mono fun x => ENNReal.ofReal_mono (shape_scaled hs x)

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
