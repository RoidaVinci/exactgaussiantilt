module

public import GaussianTilts.BalancedWord
public import GaussianTilts.Additional
public import GaussianTilts.LocalRows

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n d : ℕ}

def signs (ε : Word n) : Local.Signs (2*n) := fun i => decide (i ∈ ε.val)

theorem sign_eq (ε : Word n) (i : Fin (2*n)) : Local.sign (signs ε i) = bit ε i := by
  simp [Local.sign,signs,bit]

theorem weight_mode (ε : Word n) : weight ε = Local.mode (signs ε) := by
  ext i
  rw [Local.mode,sign_eq]
  rfl

theorem sum_weight (ε : Word n) : ∑ i, weight ε i = 0 := by
  rw [show weight ε = fun i => bit ε i / √(↑(2*n:ℕ) : ℝ) from rfl,
    ← Finset.sum_div, bit_sum, zero_div]

theorem weight_sq (hn : 0 < n) (ε : Word n) : ∑ i, weight ε i^2 = 1 := by
  rw [weight_mode]
  exact Local.mode_unit (by omega) _

theorem weight_dot (ε δ : Word n) : ∑ i, weight ε i * weight δ i = corr ε δ := by
  simp only [weight, div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.sum_div, corr]
  push_cast
  rfl

theorem weights_separation (hn : 0 < n) (ε δ : Word n) (u : ℝ) :
    (∑ i, (weight δ i - u*weight ε i)^2) = 1 + u^2 - 2*u*corr ε δ := by
  simp_rw [sub_sq, mul_pow, show ∀ i, 2 * weight δ i * (u * weight ε i) =
    2 * u * (weight ε i * weight δ i) by intro i; ring]
  rw [sum_add_distrib, sum_sub_distrib, weight_sq hn, ← mul_sum, weight_dot,
    ← mul_sum, weight_sq hn]
  ring

theorem statistic_lipschitz {m : ℕ} (b : Fin m → ℝ) :
    LipschitzWith (√(∑ i, b i^2)).toNNReal (fun z : E m => ∑ i, b i * z i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (sqrt_nonneg _), dist_eq_norm, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
    (sum_mul_sq_le_sq_mul_sq univ b (fun i => x i-y i))

theorem statistic_one (hn : 0 < n) (ε : Word n) :
    LipschitzWith 1 (statistic ε) := by
  have h := statistic_lipschitz (weight ε)
  rw [weight_sq hn] at h
  simpa [statistic] using! h

theorem projected_lip (hn : 0 < n) (ε : Word n) (w : E d) :
    LipschitzWith 1 (projected ε w) :=
  Local.reconstruction_contraction (weight_sq hn ε) w

theorem observations_lip (hn : 0 < n) {A : E d → ℝ} (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) : LipschitzWith 1 (observations A ε w) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine le_trans ?_ ((projected_lip hn ε w).dist_le_mul x y)
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using!
    hA.dist_le_mul (projected ε w x i) (projected ε w y i)

theorem statistic_shift (ε : Word n) (x : E (2*n)) (b : ℝ) :
    statistic ε (WithLp.toLp 2 (fun i => b + x i)) = statistic ε x := by
  simp only [statistic, mul_add, sum_add_distrib, ← sum_mul,
    sum_weight, zero_mul, zero_add]

end GaussianTilts.Paper.Balanced
