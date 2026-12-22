module

public import GaussianTilts.BalancedPartition

@[expose] public section

/-! Convexity of the log of a finite mean of exponentials. The proof
normalizes both endpoints before applying scalar exponential convexity. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

theorem statistic_affine (ε : Word n) (a b : ℝ) (x y : E (2*n)) :
    statistic ε (a • x + b • y) = a*statistic ε x + b*statistic ε y := by
  simp only [statistic, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
    sum_add_distrib, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => by ring)

theorem exp_normalize (ε : Word n) (l : ℝ) (x : E (2*n)) :
    exp (l*statistic ε x - log (normalizer n l x)) = likelihood ε l x := by
  rw [← log_likelihood, exp_log (likelihood_pos _ _ _)]

theorem log_normalizer_convex (n : ℕ) (l : ℝ) :
    ConvexOn ℝ Set.univ (fun x => log (normalizer n l x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  let z := a * log (normalizer n l x) + b * log (normalizer n l y)
  rw [Real.log_le_iff_le_exp (normalizer_pos _ _ _), ← div_le_one (exp_pos _)]
  calc
    normalizer n l (a • x + b • y) / exp z =
        𝔼 ε, exp (l*statistic ε (a • x + b • y) - z) := by
      simp only [normalizer, exp_sub, div_eq_mul_inv, ← expect_mul]
    _ ≤ 𝔼 ε, (a*likelihood ε l x + b*likelihood ε l y) := by
      refine expect_le_expect fun ε _ => ?_
      rw [statistic_affine, ← exp_normalize, ← exp_normalize]
      have hh := convexOn_exp.2 (Set.mem_univ (l*statistic ε x - log (normalizer n l x)))
        (Set.mem_univ (l*statistic ε y - log (normalizer n l y))) ha hb hab
      simp only [smul_eq_mul] at hh
      apply le_trans (le_of_eq (congrArg exp _)) hh
      unfold z
      ring
    _ = 1 := by
      rw [expect_add_distrib, ← mul_expect, ← mul_expect,
        likelihood_mean, likelihood_mean, mul_one, mul_one, hab]

theorem shifted_lip (ε : Word n) (v : ℝ) : LipschitzWith 1 (shifted ε v) := by
  let b : E (2*n) := WithLp.toLp 2 (fun i => weight ε i * v)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (x+b) (y+b) ≤ _
  rw [dist_add_right, NNReal.coe_one, one_mul]

theorem integrable_shifted_log (hn : 0 < n) (ε : Word n) (l v : ℝ) :
    Integrable (fun G => log (normalizer n l (shifted ε v G))) (stdGaussian (E (2*n))) :=
  lipschitz_integrable ((log_normalizer_lip hn l).comp (shifted_lip ε v))

theorem shift_affine (ε : Word n) (G : E (2*n)) (x y a b : ℝ) (hab : a+b=1) :
    shifted ε (a*x + b*y) G = a • shifted ε x G + b • shifted ε y G := by
  ext i
  change G i + weight ε i * (a*x+b*y) =
    a*(G i + weight ε i*x) + b*(G i + weight ε i*y)
  linear_combination -G i * hab

theorem ideal_concave (hn : 0 < n) (ε : Word n) (l : ℝ) :
    ConcaveOn ℝ Set.univ (ideal ε l) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hx := integrable_shifted_log hn ε l x
  have hy := integrable_shifted_log hn ε l y
  have hm := integrable_shifted_log hn ε l (a*x+b*y)
  have hh := integral_mono hm ((hx.const_mul a).add (hy.const_mul b)) (fun G => by
    rw [shift_affine _ _ _ _ _ _ hab]
    exact (log_normalizer_convex n l).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  simp only [Pi.add_def, integral_add (hx.const_mul a) (hy.const_mul b),
    integral_const_mul] at hh
  simp only [ideal, smul_eq_mul]
  linarith

end GaussianTilts.Paper.Balanced
