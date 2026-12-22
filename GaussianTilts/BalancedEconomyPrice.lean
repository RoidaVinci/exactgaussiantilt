module
public import GaussianTilts.BalancedEconomy
public import GaussianTilts.BalancedPrice

@[expose] public section

/-! Bounding every dyadic proposal price by the rational schedule. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

namespace Economy

set_option maxHeartbeats 500000

theorem start_price : initialPrice plan.a (plan.b 0) ≤ plan.W 0 := by
  rw [initialPrice,head_threshold _ (by decide)]
  have hh : exp (1.36-1) ≤ 1.434 := by
    apply exp_reduce (y := 1.02278) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
  change exp (1.36-1) / _ ≤ 1.265
  rw [div_le_iff₀ (by positivity)]
  exact hh.trans (by norm_num)

theorem price_head (j : ℕ) :
    price 1.36 1.134 0.013 (plan.size j) 1 ≤ 0.0374*(1/2)^j := by
  have he : exp (1.36-2) ≤ 0.528 := by
    apply exp_reduce (y := 0.96082) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
  have hm : (1/2:ℝ)^j * 2^j = 1 := by rw [← mul_pow]; norm_num
  dsimp only [price]
  rw [size_value,show 2*1-1 = 1 by decide,show (1:ℕ).doubleFactorial = 1 by decide]
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_one,mul_one]
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem price_end (j : ℕ) :
    price 1.36 1.134 (0.009 * 0.87^j) (plan.size (j+12)) 4 ≤ 0.00000009*(1/6)^j := by
  have h : (1:ℝ) ≤ ((1/6)*2^4*0.87^7)^j := one_le_pow₀ (by norm_num)
  have he : ((1/6:ℝ)*2^4*0.87^7)^j = (1/6)^j * (2^j)^4 * (0.87^j)^7 := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm 4 j,
      Nat.mul_comm 7 j]
  rw [he] at h
  dsimp only [price]
  rw [size_value,pow_add,show 2*4-1 = 7 by decide,
    show (7:ℕ).doubleFactorial = 105 by decide]
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*4 = 8 by norm_num]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,anchor_exp]

theorem next_price (j : ℕ) :
    price plan.a (plan.b j) (plan.gap j) (plan.size j) (plan.order (j+1)) ≤ plan.W (j+1) := by
  have hm : 0 < plan.size j := by rw [Plan.size]; change 0 < 240*2^j; positivity
  have hk : 0 < plan.order (j+1) := by unfold Plan.order; split <;> decide
  refine (Scheme.price_mono hm hk (gaps j).1 (by norm_num) (threshold_range j).1).trans ?_
  rcases lt_or_ge j 12 with hj|hj
  · have he : plan.order (j+1) = 1 := by
      simp only [plan,Plan.order,decide_eq_true_iff,ite_eq_left (show j+1 ≤ 12 by omega)]
    rw [he,head_gap j hj,charge_head j hj]
    exact price_head j
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
    have he : plan.order (j+1) = 4 := by
      simp only [plan,Plan.order,decide_eq_true_iff,ite_eq_right (show ¬j+1 ≤ 12 by omega)]
    rw [he,show j = k+12 by omega,end_gap,show k+12+1 = k+13 by omega,charge_tail]
    exact price_end k

theorem valid : plan.Valid :=
  ⟨by decide,by rw [head_threshold _ (by decide)]; norm_num,gaps,threshold_limit,
    charge_pos,start_price,next_price,charge_sum,charge_square⟩

end Economy

end GaussianTilts.Paper.Balanced.Wrapper
