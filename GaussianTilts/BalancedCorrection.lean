module

public import GaussianTilts.BalancedFactors
public import GaussianTilts.BalancedConvex

@[expose] public section

/-! Conditioning on balance inside the independent scalar Gaussian experiment.
Jensen is applied only to the correction factor. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

abbrev Inputs (n : ℕ) := Fin (2*n) → ℝ
abbrev inputLaw (n : ℕ) := Measure.pi (fun _ : Fin (2*n) => seedLaw)

variable {n : ℕ}

def logProduct (ε : Word n) (l v : ℝ) (g : Inputs n) :=
  ∑ i, log (cosh (channel n l v (bit ε i) (g i)))

def adjustment (ε : Word n) (l v : ℝ) (g : Inputs n) :=
  𝔼 δ : Word n, ∏ i, factor n l v (bit ε i) (bit δ i) (g i)

theorem channel_stat (ε δ : Word n) (l v : ℝ) (g : Inputs n) :
    l * statistic δ (shifted ε v (WithLp.toLp 2 g)) =
      ∑ i, channel n l v (bit ε i) (g i) * bit δ i := by
  rw [statistic, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [channel, shifted, weight]
  ring

theorem normalizer_factor (ε : Word n) (l v : ℝ) (g : Inputs n) :
    normalizer n l (shifted ε v (WithLp.toLp 2 g)) =
      exp (logProduct ε l v g) * adjustment ε l v g := by
  rw [normalizer, logProduct, adjustment, mul_expect, exp_sum]
  refine expect_congr rfl fun δ _ => ?_
  rw [channel_stat, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [exp_log (cosh_pos _), exp_sign _ _ (bit_mem δ i)]
  rfl

theorem adjustment_pos (ε : Word n) (l v : ℝ) (g : Inputs n) : 0 < adjustment ε l v g := by
  have h := normalizer_pos n l (shifted ε v (WithLp.toLp 2 g))
  rw [normalizer_factor] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

theorem log_adjustment (ε : Word n) (l v : ℝ) (g : Inputs n) :
    log (adjustment ε l v g) = log (normalizer n l (shifted ε v (WithLp.toLp 2 g))) -
      logProduct ε l v g := by
  rw [normalizer_factor, Real.log_mul (exp_pos _).ne' (adjustment_pos _ _ _ _).ne', log_exp]
  ring

theorem logProduct_integrable (ε : Word n) (l v : ℝ) :
    Integrable (logProduct ε l v) (inputLaw n) :=
  integrable_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin (2*n) => seedLaw)
    (i := i) (channel_log n l v (bit ε i))

theorem logProduct_mean (ε : Word n) (l v : ℝ) :
    (∫ g, logProduct ε l v g ∂inputLaw n) = 2*(n:ℝ) * meanLog n l v := by
  unfold logProduct
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (μ := fun _ : Fin (2*n) => seedLaw)
    (i := i) (channel_log n l v (bit ε i)))]
  have h (i : Fin (2*n)) :
      (∫ g, log (cosh (channel n l v (bit ε i) (g i))) ∂inputLaw n) = meanLog n l v :=
    (integral_comp_eval (i := i) (μ := fun _ : Fin (2*n) => seedLaw)
      (channel_log n l v (bit ε i)).aestronglyMeasurable).trans
        (channel_log_mean n l v _ (bit_mem ε i))
  simp [h]

theorem adjustment_integrable (ε : Word n) (l v : ℝ) :
    Integrable (adjustment ε l v) (inputLaw n) :=
  integrable_expect (fun δ : Word n => Integrable.fintype_prod (μ := fun _ : Fin (2*n) => seedLaw)
    (fun i => factor_integrable n l v (bit ε i) (bit δ i)))

theorem adjustment_mean (ε : Word n) (l v : ℝ) :
    (∫ g, adjustment ε l v g ∂inputLaw n) = correction n (meanBias n l v) := by
  unfold adjustment
  rw [integral_expect (fun δ : Word n =>
    Integrable.fintype_prod (μ := fun _ : Fin (2*n) => seedLaw)
      (fun i => factor_integrable n l v (bit ε i) (bit δ i))), ← balance_polynomial n ε]
  refine expect_congr rfl fun δ _ => ?_
  rw [integral_fintype_prod_eq_prod (fun i => factor n l v (bit ε i) (bit δ i))]
  exact prod_congr rfl fun i _ => factor_mean n l v _ _ (bit_mem ε i)

theorem input_push (n : ℕ) :
    MeasurePreserving (WithLp.toLp 2) (inputLaw n) (stdGaussian (E (2*n))) :=
  ⟨(PiLp.continuous_toLp 2 (fun _ : Fin (2*n) => ℝ)).measurable, map_pi_eq_stdGaussian⟩

theorem ideal_lower (hn : 0 < n) (ε : Word n) (l v : ℝ) :
    sharper n l v ≤ ideal ε l v := by
  have hp := input_push n
  have hi := integrable_shifted_log hn ε l v
  have hm := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  simp only [Function.comp_def] at hm
  have hl : Integrable (fun g => log (adjustment ε l v g)) (inputLaw n) := by
    simp_rw [log_adjustment]
    exact hm.sub (logProduct_integrable ε l v)
  have he : Integrable (fun g => exp (log (adjustment ε l v g))) (inputLaw n) := by
    simp_rw [exp_log (adjustment_pos _ _ _ _)]
    exact adjustment_integrable ε l v
  have hu := Local.mean_le_log_moment hl he
  simp_rw [exp_log (adjustment_pos _ _ _ _), adjustment_mean, log_adjustment] at hu
  rw [integral_sub hm (logProduct_integrable ε l v), logProduct_mean] at hu
  have hI := integral_map hp.measurable.aemeasurable
    (f := fun G => log (normalizer n l (shifted ε v G))) (by
      rw [hp.map_eq]
      exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at hI
  unfold ideal
  rw [hI]
  change l*v - 2*(n:ℝ)*meanLog n l v - log (correction n (meanBias n l v)) ≤ _
  linarith

end GaussianTilts.Paper.Balanced
