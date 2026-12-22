module

public import GaussianTilts.BalancedIdealLaw

@[expose] public section

/-! Pointwise identities for the ideal Gibbs measure on unit vectors.
All directions lie in the codimension-one hyperplane perpendicular
to the vector of ones. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

def direction (ε : Word n) : E (2*n) := WithLp.toLp 2 (weight ε)
def flat (n : ℕ) : E (2*n) := WithLp.toLp 2 (fun _ => 1 / √(↑(2*n:ℕ):ℝ))
def centre (n : ℕ) (l : ℝ) (x : E (2*n)) :=
  (count n)⁻¹ • ∑ ε, likelihood ε l x • direction ε
def uncertainty (n : ℕ) (l : ℝ) (x : E (2*n)) := 1 - ‖centre n l x‖^2

theorem inner_direction (ε : Word n) (x : E (2*n)) : ⟪direction ε,x⟫ = statistic ε x := by
  simp [direction,statistic,PiLp.inner_apply,mul_comm]

theorem direction_sq (hn : 0 < n) (ε : Word n) : ‖direction ε‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,inner_direction,statistic]
  exact (sum_congr rfl fun i _ => (sq (weight ε i)).symm).trans (weight_sq hn ε)

theorem direction_norm (hn : 0 < n) (ε : Word n) : ‖direction ε‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [direction_sq hn,one_pow])

theorem flat_sq (hn : 0 < n) : ‖flat n‖^2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [flat,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt (Nat.cast_nonneg _),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_pow]
  exact mul_div_cancel₀ _ (by positivity)

theorem direction_flat (ε : Word n) : ⟪direction ε,flat n⟫ = 0 := by
  rw [inner_direction,statistic]
  change (∑ i, weight ε i * (1 / √(↑(2*n:ℕ):ℝ))) = 0
  rw [← sum_mul,sum_weight,zero_mul]

theorem centre_inner (n : ℕ) (l : ℝ) (x z : E (2*n)) :
    ⟪centre n l x,z⟫ = 𝔼 ε, likelihood ε l x * ⟪direction ε,z⟫ := by
  rw [centre,real_inner_smul_left,sum_inner,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  simp only [real_inner_smul_left,count]

theorem centre_flat (n : ℕ) (l : ℝ) (x : E (2*n)) : ⟪centre n l x,flat n⟫ = 0 := by
  simp [centre_inner,direction_flat]

theorem centre_statement (n : ℕ) (l : ℝ) (x : E (2*n)) :
    (𝔼 ε, likelihood ε l x * ⟪direction ε,centre n l x⟫) = ‖centre n l x‖^2 := by
  rw [← centre_inner,real_inner_self_eq_norm_sq]

theorem spread_mean (hn : 0 < n) (l : ℝ) (x : E (2*n)) :
    (𝔼 ε, likelihood ε l x * ‖direction ε - centre n l x‖^2) = uncertainty n l x := by
  simp only [norm_sub_sq_real,direction_sq hn,mul_add,mul_sub,mul_one,expect_add_distrib,
    expect_sub_distrib, mul_left_comm (likelihood _ _ _) (2:ℝ), ← mul_expect, ← expect_mul,
    likelihood_mean,centre_statement,uncertainty]
  ring

theorem gap_mean (hn : 0 < n) (l : ℝ) (x : E (2*n)) :
    (𝔼 ε, likelihood ε l x * ⟪direction ε - centre n l x,direction ε⟫) =
      uncertainty n l x := by
  have he (v : E (2*n)) : ⟪centre n l x,v⟫ = ⟪v,centre n l x⟫ := real_inner_comm _ _
  simp only [inner_sub_left,real_inner_self_eq_norm_sq,direction_sq hn,
    he,mul_sub,mul_one,expect_sub_distrib,likelihood_mean,
    centre_statement,uncertainty]

theorem uncertainty_nonneg (hn : 0 < n) (l : ℝ) (x : E (2*n)) :
    0 ≤ uncertainty n l x := by
  rw [← spread_mean hn]
  exact expect_nonneg fun _ _ => mul_nonneg (likelihood_pos _ _ _).le (sq_nonneg _)

theorem centre_norm (hn : 0 < n) (l : ℝ) (x : E (2*n)) : ‖centre n l x‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact sub_nonneg.mp (uncertainty_nonneg hn l x)

theorem centre_continuous (hn : 0 < n) (l : ℝ) : Continuous (centre n l) := by
  have h (ε : Word n) := (likelihood_lip hn ε l).continuous
  unfold centre
  fun_prop

theorem centre_sq_integrable (hn : 0 < n) (l : ℝ) :
    Integrable (fun x => ‖centre n l x‖^2) (stdGaussian (E (2*n))) := by
  have hc := centre_continuous hn l
  refine (integrable_const 1).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp (uncertainty_nonneg hn _ _)

theorem uncertainty_integrable (hn : 0 < n) (l : ℝ) :
    Integrable (uncertainty n l) (stdGaussian (E (2*n))) :=
  (integrable_const _).sub (centre_sq_integrable hn l)

end GaussianTilts.Paper.Balanced
