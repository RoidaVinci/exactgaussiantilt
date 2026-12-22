module

public import GaussianTilts.BalancedLikelihood
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Hyperbolic factors of the ideal sign experiment. One column needs
only two scalar Gaussian integrals, since opposing means are reflections. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

def channel (n : ℕ) (l v b g : ℝ) :=
  l * (g + b / √(↑(2*n:ℕ) : ℝ) * v) / √(↑(2*n:ℕ) : ℝ)

def meanBias (n : ℕ) (l v : ℝ) := ∫ g, tanh (scalar n l v g) ∂seedLaw

def meanLog (n : ℕ) (l v : ℝ) := ∫ g, log (cosh (scalar n l v g)) ∂seedLaw

variable {n : ℕ}

theorem channel_plus (n : ℕ) (l v g : ℝ) : channel n l v 1 g = scalar n l v g := by
  unfold channel scalar
  ring

theorem channel_minus (n : ℕ) (l v g : ℝ) : channel n l v (-1) (-g) = -scalar n l v g := by
  unfold channel scalar
  ring

theorem channel_integrable (n : ℕ) (l v b : ℝ) : Integrable (channel n l v b) seedLaw := by
  have hi : Integrable (fun x : ℝ => x) seedLaw := IsGaussian.integrable_id
  exact ((hi.add (integrable_const _)).const_mul _).div_const _

theorem channel_tanh (n : ℕ) (l v b : ℝ) :
    Integrable (fun g => tanh (channel n l v b g)) seedLaw := by
  refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · simp only [channel,tanh_eq_sinh_div_cosh]
    apply Continuous.aestronglyMeasurable
    fun_prop (disch := exact fun _ => (cosh_pos _).ne')
  · rw [Real.norm_eq_abs]
    exact (abs_tanh_lt_one _).le

theorem channel_log (n : ℕ) (l v b : ℝ) :
    Integrable (fun g => log (cosh (channel n l v b g))) seedLaw := by
  refine (channel_integrable n l v b).norm.mono' ?_ (Filter.Eventually.of_forall fun g => ?_)
  · apply Continuous.aestronglyMeasurable
    exact (continuous_cosh.comp (by unfold channel; fun_prop)).log (fun _ => (cosh_pos _).ne')
  · simpa [Real.norm_eq_abs] using Local.log_cosh_lip (channel n l v b g) 0

theorem seed_reflect {f : ℝ → ℝ} (_hf : Integrable f seedLaw) :
    (∫ g, f g ∂seedLaw) = ∫ g, f (-g) ∂seedLaw := by
  have hp : MeasurePreserving (fun g : ℝ => -g) seedLaw seedLaw :=
    ⟨measurable_neg,by simp [seedLaw,gaussianReal_map_neg]⟩
  exact (hp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding f).symm

theorem channel_tanh_mean (n : ℕ) (l v b : ℝ) (hb : b = 1 ∨ b = -1) :
    (∫ g, tanh (channel n l v b g) ∂seedLaw) = b * meanBias n l v := by
  rcases hb with rfl|rfl
  · simp only [channel_plus, one_mul, meanBias]
  · rw [seed_reflect (channel_tanh _ _ _ _)]
    simp only [channel_minus,tanh_neg,integral_neg,neg_one_mul,meanBias]

theorem channel_log_mean (n : ℕ) (l v b : ℝ) (hb : b = 1 ∨ b = -1) :
    (∫ g, log (cosh (channel n l v b g)) ∂seedLaw) = meanLog n l v := by
  rcases hb with rfl|rfl
  · simp only [channel_plus,meanLog]
  · rw [seed_reflect (channel_log _ _ _ _)]
    simp only [channel_minus,cosh_neg,meanLog]

def factor (n : ℕ) (l v b c g : ℝ) := 1 + tanh (channel n l v b g) * c

theorem factor_integrable (n : ℕ) (l v b c : ℝ) : Integrable (factor n l v b c) seedLaw :=
  (integrable_const 1).add ((channel_tanh _ _ _ _).mul_const c)

theorem factor_mean (n : ℕ) (l v b c : ℝ) (hb : b = 1 ∨ b = -1) :
    (∫ g, factor n l v b c g ∂seedLaw) = 1 + meanBias n l v * b * c := by
  unfold factor
  rw [integral_add (integrable_const _) ((channel_tanh _ _ _ _).mul_const _),
    integral_mul_const, channel_tanh_mean n l v b hb, integral_const, probReal_univ,
    one_smul, mul_comm b]

end GaussianTilts.Paper.Balanced
