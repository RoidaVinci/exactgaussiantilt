module

public import GaussianTilts.BalancedMeans

@[expose] public section

/-! Finite Gibbs likelihoods. Integrability is proved independently of
the later Jensen and comparison arguments. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n d : ℕ} {A : E d → ℝ}

theorem normalizer_pos (n : ℕ) (l : ℝ) (a : E (2*n)) : 0 < normalizer n l a :=
  expect_pos (fun _ _ => exp_pos _) univ_nonempty

theorem likelihood_pos (ε : Word n) (l : ℝ) (a : E (2*n)) : 0 < likelihood ε l a :=
  div_pos (exp_pos _) (normalizer_pos _ _ _)

theorem likelihood_mean (n : ℕ) (l : ℝ) (a : E (2*n)) :
    (𝔼 ε : Word n, likelihood ε l a) = 1 := by
  simp only [likelihood, div_eq_mul_inv, ← expect_mul]
  exact mul_inv_cancel₀ (normalizer_pos _ _ _).ne'

theorem log_likelihood (ε : Word n) (l : ℝ) (a : E (2*n)) :
    log (likelihood ε l a) = l * statistic ε a - log (normalizer n l a) := by
  rw [likelihood, Real.log_div (exp_pos _).ne' (normalizer_pos _ _ _).ne', log_exp]

theorem normalizer_shift (n : ℕ) (l : ℝ) (x : E (2*n)) (b : ℝ) :
    normalizer n l (WithLp.toLp 2 (fun i => b + x i)) = normalizer n l x := by
  simp only [normalizer, statistic_shift]

theorem normalizer_sub_le (hn : 0 < n) (l : ℝ) (a b : E (2*n)) :
    log (normalizer n l a) - log (normalizer n l b) ≤ |l| * dist a b := by
  rw [← Real.log_div (normalizer_pos _ _ _).ne' (normalizer_pos _ _ _).ne',
    log_le_iff_le_exp (div_pos (normalizer_pos _ _ _) (normalizer_pos _ _ _)),
    div_le_iff₀ (normalizer_pos _ _ _), normalizer, normalizer, mul_expect]
  refine expect_le_expect fun δ _ => ?_
  rw [← exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  have hh := (statistic_one hn δ).dist_le_mul a b
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at hh
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem log_normalizer_lip (hn : 0 < n) (l : ℝ) :
    LipschitzWith ‖l‖₊ (fun a => log (normalizer n l a)) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨normalizer_sub_le hn l a b, by rw [dist_comm]; exact normalizer_sub_le hn l b a⟩

theorem integral_log_normalizer (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (l : ℝ) :
    Integrable (fun G => log (normalizer n l (observations A ε w G)))
      (stdGaussian (Columns d n)) :=
  lipschitz_integrable ((log_normalizer_lip hn l).comp (observations_lip hn hA ε w))

theorem integrable_log_likelihood (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (l : ℝ) :
    Integrable (fun G => log (likelihood ε l (observations A ε w G)))
      (stdGaussian (Columns d n)) := by
  simp_rw [log_likelihood]
  exact ((lipschitz_integrable (stat_lip hn hA ε ε w)).const_mul l).sub
    (integral_log_normalizer hn hA ε w l)

theorem log_likelihood_integral (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (l : ℝ) :
    (∫ G, log (likelihood ε l (observations A ε w G)) ∂stdGaussian (Columns d n)) =
      l * slope n A w -
        ∫ G, log (normalizer n l (observations A ε w G)) ∂stdGaussian (Columns d n) := by
  simp_rw [log_likelihood]
  rw [integral_sub ((lipschitz_integrable (stat_lip hn hA ε ε w)).const_mul l)
    (integral_log_normalizer hn hA ε w l), integral_const_mul, stat_centred hn hA]

end GaussianTilts.Paper.Balanced
