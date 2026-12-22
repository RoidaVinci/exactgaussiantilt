module

public import GaussianTilts.PoolResidualTail

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

def deviation := √17/4

theorem deviation_pos : 0 < deviation := by unfold deviation; positivity

theorem difference (x y z : ℝ) :
    (4/√17*x + 1/√17*y) - (z + (-(1/√17)*x+4/√17*y)/4) =
    deviation*x-z := by
  unfold deviation
  field_simp
  nlinarith [congrArg (·*x) (sq_sqrt (by norm_num : (0:ℝ) ≤ 17))]

theorem call_eq (z : ℝ) :
    (∫⁻ y, call (z+y/4) ∂seedLaw) = ∫⁻ x, payoff (deviation*x-z) ∂seedLaw := by
  have hm : Measurable (Function.uncurry (fun x y => payoff (x-(z+y/4)))) :=
    payoff_m.comp (measurable_fst.sub (measurable_const.add (measurable_snd.div_const _)))
  have hs : (4/√17)^2 + (1/√17)^2 = (1:ℝ) := by
    rw [div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
    norm_num
  refine (lintegral_lintegral_swap hm.aemeasurable).symm.trans ?_
  rw [pair (by positivity) (by positivity) hs hm]
  simp_rw [difference]
  simp

theorem call_bound : Dominates (2^4) call (ENNReal.ofReal (tail 4.75 deviation)) := by
  intro z
  have hr : rate * 2^4 = 4.75 := by norm_num [rate]
  have hs : √((2:ℝ)^4) = 4 := by
    rw [show (2:ℝ)^4 = 4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  rw [hs,call_eq,factor,hr]
  exact tail_bound (by norm_num) deviation_pos z

theorem tail_numeric : tail 4.75 deviation ≤ 0.00042 := by
  have hd : 1.03 ≤ deviation := by
    rw [deviation,le_div_iff₀ (by norm_num : (0:ℝ) < 4),
      le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have he : (4.75*deviation)^2/2 + (1-4.75)*4.25 = -3.951171875 := by
    rw [deviation,mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
    norm_num
  have ha : exp (-3.951171875) ≤ 0.7812^16 := by
    apply Arc.exp_reduce (y:=0.7812) <;>
      norm_num [Arc.polynomial,Finset.sum_range_succ,Nat.factorial]
  have := deviation_pos
  rw [tail,he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Residual

/-- The mean residual mass of the 16-anchor experiment, uniformly in the
dimension and objective. The only external premise is the ordinary
Gaussian increasing rearrangement principle. -/
theorem residual_mass {d : ℕ} {f : E d → ℝ} (rearrange : Ehrhard) (hl : Lip 1 f) :
    (∫⁻ z, ENNReal.ofReal (residual f z) ∂poolLaw d) ≤ ENNReal.ofReal 0.000079 := by
  refine (Residual.reduction rearrange hl).trans
    ((Residual.tree 4 Residual.call_m Residual.call_bound).trans ?_)
  refine (mul_le_mul' (ENNReal.ofReal_mono Residual.tail_numeric)
    (ENNReal.ofReal_mono Residual.debit_bound)).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 0.00042)]
  exact ENNReal.ofReal_mono (by norm_num)

end GaussianTilts.Paper.Balanced.Wrapper
