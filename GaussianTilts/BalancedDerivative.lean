module

public import GaussianTilts.BalancedGibbs

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n m : ℕ}

def dual (x : E m) := InnerProductSpace.toDual ℝ (E m) x

theorem dual_apply (x y : E m) : dual x y = ⟪x,y⟫ := rfl

theorem dual_norm (x : E m) : ‖dual x‖ = ‖x‖ := (InnerProductSpace.toDual ℝ (E m)).norm_map x

theorem statistic_hasFDerivAt (ε : Word n) (x : E (2*n)) :
    HasFDerivAt (statistic ε) (dual (direction ε)) x := by
  rw [show statistic ε = (dual (direction ε)) from
    funext fun y => (inner_direction ε y).symm]
  exact (dual (direction ε)).hasFDerivAt

def partitionDerivative (n : ℕ) (l : ℝ) (x : E (2*n)) :=
  (count n)⁻¹ • ∑ ε, exp (l * statistic ε x) • (l • dual (direction ε))

theorem normalizer_hasFDerivAt (n : ℕ) (l : ℝ) (x : E (2*n)) :
    HasFDerivAt (normalizer n l) (partitionDerivative n l x) x := by
  have h : HasFDerivAt (fun y => ∑ ε : Word n, exp (l * statistic ε y))
      (∑ ε, exp (l * statistic ε x) • (l • dual (direction ε))) x :=
    HasFDerivAt.fun_sum fun ε _ => ((statistic_hasFDerivAt ε x).const_mul l).exp
  have he : normalizer n l = fun y => (count n)⁻¹ * ∑ ε : Word n, exp (l * statistic ε y) := by
    ext1 y
    rw [normalizer,Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rfl
  rw [he]
  exact h.const_mul _

theorem log_normalizer_hasFDerivAt (n : ℕ) (l : ℝ) (x : E (2*n)) :
    HasFDerivAt (fun y => log (normalizer n l y)) (l • dual (centre n l x)) x := by
  have h := (normalizer_hasFDerivAt n l x).log (normalizer_pos _ _ _).ne'
  convert! h using 1
  ext y
  simp only [partitionDerivative,_root_.smul_apply,_root_.sum_apply,
    smul_eq_mul,dual_apply,centre_inner,Fintype.expect_eq_sum_div_card,div_eq_inv_mul,
    mul_sum,count]
  refine sum_congr rfl fun ε _ => ?_
  unfold likelihood
  ring

theorem log_likelihood_hasFDerivAt (ε : Word n) (l : ℝ) (x : E (2*n)) :
    HasFDerivAt (fun y => log (likelihood ε l y))
      (l • dual (direction ε - centre n l x)) x := by
  simp_rw [log_likelihood]
  have h := ((statistic_hasFDerivAt ε x).const_mul l).sub
    (log_normalizer_hasFDerivAt n l x)
  convert! h using 1
  rw [dual,map_sub,smul_sub]
  rfl

theorem likelihood_hasFDerivAt (ε : Word n) (l : ℝ) (x : E (2*n)) :
    HasFDerivAt (likelihood ε l)
      ((likelihood ε l x * l) • dual (direction ε - centre n l x)) x := by
  have h := (log_likelihood_hasFDerivAt ε l x).exp
  simp_rw [exp_log (likelihood_pos _ _ _),smul_smul] at h
  exact h

theorem gradient_sq (ε : Word n) (l : ℝ) (x : E (2*n)) :
    ‖fderiv ℝ (fun z => log (likelihood ε l z)) x‖^2 =
      l^2 * ‖direction ε - centre n l x‖^2 := by
  rw [(log_likelihood_hasFDerivAt ε l x).fderiv,norm_smul,Real.norm_eq_abs,
    dual_norm,mul_pow,sq_abs]

end GaussianTilts.Paper.Balanced
