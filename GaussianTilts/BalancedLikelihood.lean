module

public import GaussianTilts.BalancedMGF
public import GaussianTilts.BalancedPartition

@[expose] public section

/-! Lemma 19. Subtract a common multiple of the selected statistic before
applying Jensen. The squared Lipschitz constant retains the correlation
of the two sign patterns until the final finite average. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n d : ℕ} {A : E d → ℝ}

def contrast (ε δ : Word n) (u : ℝ) (a : E (2*n)) :=
  statistic δ a - u*statistic ε a

def scale (ε δ : Word n) (u : ℝ) : ℝ≥0 :=
  (√(∑ i, (weight δ i - u*weight ε i)^2)).toNNReal

theorem contrast_lip (hn : 0 < n) (hA : LipschitzWith 1 A) (ε δ : Word n)
    (w : E d) (u : ℝ) :
    LipschitzWith (scale ε δ u) (fun G => contrast ε δ u (observations A ε w G)) := by
  have h := (statistic_lipschitz (fun i => weight δ i - u*weight ε i)).comp
    (observations_lip hn hA ε w)
  rw [mul_one] at h
  simpa only [contrast, statistic, scale, Function.comp_def, sub_mul, sum_sub_distrib,
    mul_assoc, mul_sum] using! h

theorem contrast_mean (hn : 0 < n) (hA : LipschitzWith 1 A) (ε δ : Word n)
    (w : E d) (u : ℝ) :
    (∫ G, contrast ε δ u (observations A ε w G) ∂stdGaussian (Columns d n)) =
      (corr ε δ - u) * slope n A w := by
  unfold contrast
  rw [integral_sub (lipschitz_integrable (stat_lip hn hA ε δ w))
    ((lipschitz_integrable (stat_lip hn hA ε ε w)).const_mul _),
    integral_const_mul, stat_centred hn hA, stat_mean hn hA, sub_mul]

theorem scale_sq (hn : 0 < n) (ε δ : Word n) (u : ℝ) :
    (scale ε δ u : ℝ)^2 = 1 + u^2 - 2*u*corr ε δ := by
  rw [scale, Real.coe_toNNReal _ (sqrt_nonneg _), Real.sq_sqrt (by positivity),
    weights_separation hn]

theorem contrast_exp (hn : 0 < n) (hA : LipschitzWith 1 A) (ε δ : Word n)
    (w : E d) (l u : ℝ) :
    (∫ G, exp (l * contrast ε δ u (observations A ε w G)) ∂stdGaussian (Columns d n)) ≤
      exp (l^2 * (1+u^2)/2 - l*u*slope n A w) *
        exp ((l*slope n A w - l^2*u) * corr ε δ) := by
  apply (lipschitz_exp_bound (contrast_lip hn hA ε δ w u) l).trans
  rw [contrast_mean hn hA, scale_sq hn, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

def logRatio (ε : Word n) (l u : ℝ) (a : E (2*n)) :=
  log (normalizer n l a) - l*u*statistic ε a

theorem logRatio_exp (ε : Word n) (l u : ℝ) (a : E (2*n)) :
    exp (logRatio ε l u a) = 𝔼 δ, exp (l * contrast ε δ u a) := by
  rw [logRatio, exp_sub, exp_log (normalizer_pos _ _ _), normalizer, div_eq_mul_inv, expect_mul]
  refine expect_congr rfl fun δ _ => ?_
  rw [← div_eq_mul_inv, ← exp_sub, contrast, mul_sub, mul_assoc]

theorem logRatio_integrable (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (l u : ℝ) :
    Integrable (fun G => logRatio ε l u (observations A ε w G)) (stdGaussian (Columns d n)) :=
  (integral_log_normalizer hn hA ε w l).sub
    ((lipschitz_integrable (stat_lip hn hA ε ε w)).const_mul _)

theorem size_mgf (hn : 0 < n) (ε : Word n) (s : ℝ) :
    (𝔼 δ : Word n, Real.exp (s * corr ε δ)) ≤ exp (s^2/(2*effectiveSize n)) := by
  apply (sign_mgf n hn ε s).trans
  refine le_of_eq (congrArg Real.exp ?_)
  unfold effectiveSize
  field_simp

theorem logRatio_mean (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (l u : ℝ) :
    (∫ G, logRatio ε l u (observations A ε w G) ∂stdGaussian (Columns d n)) ≤
      l^2 * (1+u^2)/2 - l*u*slope n A w +
        (l*slope n A w - l^2*u)^2 / (2*effectiveSize n) := by
  have hi (δ : Word n) := lipschitz_exp_integrable (contrast_lip hn hA ε δ w u) l
  have ht : Integrable (fun G => exp (logRatio ε l u (observations A ε w G)))
      (stdGaussian (Columns d n)) := by
    simp_rw [logRatio_exp]
    exact integrable_expect hi
  apply (Local.mean_le_log_moment (logRatio_integrable hn hA ε w l u) ht).trans
  rw [log_le_iff_le_exp (integral_exp_pos ht), exp_add]
  simp_rw [logRatio_exp]
  rw [integral_expect hi]
  apply le_trans (expect_le_expect (fun δ _ => contrast_exp hn hA ε δ w l u))
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (size_mgf hn ε _) (exp_pos _).le

theorem likelihood_bound (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (l u : ℝ) :
    l*slope n A w - l^2*(1+u^2)/2 -
      (l*slope n A w - l^2*u)^2 / (2*effectiveSize n) ≤
        ∫ G, log (likelihood ε l (observations A ε w G)) ∂stdGaussian (Columns d n) := by
  have h := logRatio_mean hn hA ε w l u
  unfold logRatio at h
  rw [integral_sub (integral_log_normalizer hn hA ε w l)
    ((lipschitz_integrable (stat_lip hn hA ε ε w)).const_mul _),
    integral_const_mul, stat_centred hn hA] at h
  rw [log_likelihood_integral hn hA]
  linarith

theorem effective_pos (hn : 0 < n) : 0 < effectiveSize n := by
  unfold effectiveSize
  positivity

theorem optimize (hn : 0 < n) (v l : ℝ) :
    let u := l*v/(effectiveSize n+l^2)
    lower n l v = l*v - l^2*(1+u^2)/2 - (l*v - l^2*u)^2 / (2*effectiveSize n) := by
  have hm := effective_pos hn
  dsimp only [lower]
  field_simp
  ring

theorem lemma19 : SignLikelihood := by
  intro d n hn A hA ε w l _
  refine ⟨integrable_log_likelihood hn hA ε w l, ?_⟩
  exact le_trans (le_of_eq (optimize hn _ _)) (likelihood_bound hn hA ε w l _)

end GaussianTilts.Paper.Balanced
