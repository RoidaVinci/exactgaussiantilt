module

public import GaussianTilts.BalancedHolley
public import GaussianTilts.BalancedConvex

@[expose] public section

/-! The ideal Gaussian likelihood has a common law over every balanced
pattern. It is a bounded positive density, with a Lipschitz logarithm. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

def count (n : ℕ) : ℝ := Fintype.card (Word n)

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

theorem likelihood_le (ε : Word n) (l : ℝ) (x : E (2*n)) : likelihood ε l x ≤ count n := by
  have h := likelihood_mean n l x
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity),one_mul] at h
  exact (single_le_sum (f := fun δ => likelihood δ l x)
    (fun _ _ => (likelihood_pos _ _ _).le) (mem_univ ε)).trans_eq h

theorem log_likelihood_lip (hn : 0 < n) (ε : Word n) (l : ℝ) :
    LipschitzWith (2*‖l‖₊) (fun x => log (likelihood ε l x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,log_likelihood,log_likelihood,sub_sub_sub_comm,← mul_sub]
  have hs := (statistic_one hn ε).dist_le_mul x y
  have hz := (log_normalizer_lip hn l).dist_le_mul x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at hs
  rw [Real.dist_eq] at hz
  apply (abs_sub _ _).trans
  rw [abs_mul,NNReal.coe_mul,NNReal.coe_two, mul_assoc,two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hz

theorem exp_sub_le {u v C : ℝ} (hu : 0 < u) (hv : 0 < v) (hC : u ≤ C) :
    u - v ≤ C * |log u - log v| := by
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne',le_sub_iff_add_le, le_div_iff₀ hu] at h
  exact le_trans (show u-v ≤ u*(log u-log v) by linarith)
    ((mul_le_mul_of_nonneg_left (le_abs_self _) hu.le).trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _)))

theorem likelihood_lip (hn : 0 < n) (ε : Word n) (l : ℝ) :
    LipschitzWith ((count n).toNNReal*(2*‖l‖₊)) (likelihood ε l) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,NNReal.coe_mul,Real.coe_toNNReal _ (count_pos n).le,mul_assoc]
  have hh := (log_likelihood_lip hn ε l).dist_le_mul x y
  rw [Real.dist_eq] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (count_pos n).le)
  rw [abs_sub_le_iff]
  exact ⟨exp_sub_le (likelihood_pos _ _ _) (likelihood_pos _ _ _) (likelihood_le _ _ _),
    by rw [abs_sub_comm]; exact exp_sub_le (likelihood_pos _ _ _) (likelihood_pos _ _ _) (likelihood_le _ _ _)⟩

def likelihoodTest (hn : 0 < n) (ε : Word n) (l : ℝ) : Interpolation.Test (2*n) where
  f := likelihood ε l
  A := count n
  K := (count n).toNNReal*(2*‖l‖₊)
  lip := likelihood_lip hn ε l
  bound x := by rw [abs_of_pos (likelihood_pos _ _ _)]; exact likelihood_le _ _ _

theorem likelihood_integrable (hn : 0 < n) (ε : Word n) (l : ℝ) :
    Integrable (likelihood ε l) (stdGaussian (E (2*n))) := (likelihoodTest hn ε l).int

theorem likelihood_log_integrable (hn : 0 < n) (ε : Word n) (l : ℝ) :
    Integrable (fun x => likelihood ε l x * log (likelihood ε l x)) (stdGaussian (E (2*n))) :=
  (likelihoodTest hn ε l).integrable_mul measurable_id
    (lipschitz_integrable (log_likelihood_lip hn ε l))

def reorderIso (σ : Equiv.Perm (Fin (2*n))) : E (2*n) ≃ₗᵢ[ℝ] E (2*n) where
  toFun := reorder σ
  invFun := reorder σ.symm
  left_inv x := by ext i; simp [reorder]
  right_inv x := by ext i; simp [reorder]
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp σ (fun i => ‖x i‖^2)

theorem same_distribution (ε δ : Word n) (l : ℝ) :
    (stdGaussian (E (2*n))).map (likelihood ε l) =
      (stdGaussian (E (2*n))).map (likelihood δ l) := by
  obtain ⟨σ,rfl⟩ := word_transitive ε δ
  have hp : MeasurePreserving (reorder σ) (stdGaussian (E (2*n))) (stdGaussian (E (2*n))) :=
    ⟨(reorderIso σ).continuous.measurable,stdGaussian_map (reorderIso σ)⟩
  have hc : Measurable (likelihood ε l) := by
    unfold likelihood normalizer statistic
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  rw [show likelihood (permuteWord σ ε) l = likelihood ε l ∘ reorder σ from
    funext fun x => (likelihood_reorder ε σ x l).symm,← Measure.map_map hc hp.measurable,
    hp.map_eq]

theorem integral_uniform (hn : 0 < n) (ε : Word n) (l : ℝ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (likelihood ε l x) ∂stdGaussian (E (2*n))) =
      𝔼 δ, ∫ x, g (likelihood δ l x) ∂stdGaussian (E (2*n)) := by
  have hi (δ : Word n) :
      (∫ x, g (likelihood δ l x) ∂stdGaussian (E (2*n))) =
        ∫ x, g (likelihood ε l x) ∂stdGaussian (E (2*n)) := by
    rw [← integral_map (likelihood_lip hn δ l).continuous.aemeasurable hg.aestronglyMeasurable,
      same_distribution δ ε,integral_map (likelihood_lip hn ε l).continuous.aemeasurable
        hg.aestronglyMeasurable]
  conv_rhs =>
    arg 2
    ext δ
    rw [hi δ]
  rw [Fintype.expect_const]

theorem likelihood_mass (hn : 0 < n) (ε : Word n) (l : ℝ) :
    (∫ x, likelihood ε l x ∂stdGaussian (E (2*n))) = 1 := by
  have h := integral_uniform hn ε l measurable_id
  simp only [id] at h
  rw [h,← integral_expect (fun δ => likelihood_integrable hn δ l)]
  simp [likelihood_mean]

theorem log_likelihood_concave (ε : Word n) (l : ℝ) :
    ConcaveOn ℝ Set.univ (fun x => log (likelihood ε l x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := (log_normalizer_convex n l).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [log_likelihood, statistic_affine,smul_eq_mul] at h ⊢
  linarith

end GaussianTilts.Paper.Balanced
