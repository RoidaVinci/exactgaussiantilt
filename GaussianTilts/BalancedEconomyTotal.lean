module
public import GaussianTilts.BalancedEconomyPrice

@[expose] public section

/-! The two geometric continuations and a numerical upper bound on the full mean work. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

namespace Economy

open Finset
set_option maxHeartbeats 2000000

def billSum (j : ℕ) := plan.W j * fixedBudget.extra plan j

theorem bill_tail (j : ℕ) :
    billSum (j+13) = 0.00000009*2.624*(1/6)^j +
      (0.00000009*240*2^13*2.624)*(1/3)^j := by
  have he : plan.pair (j+13) = false := by
    simp only [plan,decide_eq_false_iff_not]; omega
  rw [billSum,charge_tail,Budget.extra,ite_eq_right (by omega : ¬ j+13 = 0),he,
    ite_eq_right (by decide : ¬false = true),size_value,pow_add]
  rw [show (1/3:ℝ) = 2*(1/6) by norm_num,mul_pow]
  simp only [fixedBudget]
  ring

theorem bill_tail_sum :
    (∑' j, billSum (j+13)) = 0.00000009*2.624*6/5 +
      0.00000009*240*2^13*2.624*3/2 := by
  have h₁ := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)
  have h₂ := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  simp only [bill_tail]
  rw [Summable.tsum_add (h₁.mul_left _) (h₂.mul_left _),tsum_mul_left,tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)]
  norm_num

theorem bills_summable : Summable billSum := by
  rw [← summable_nat_add_iff 13]
  simp only [bill_tail]
  exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

theorem charge_total : plan.total = 1.33978184628125 := by
  rw [Plan.total,← charge_sum.sum_add_tsum_nat_add 13]
  simp only [charge_tail,tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)]
  norm_num [sum_range_succ,plan,charge]

theorem billed_total : (∑' j, billSum j) = 14.94620374384200 := by
  rw [← bills_summable.sum_add_tsum_nat_add 13,bill_tail_sum]
  norm_num [billSum,sum_range_succ,plan,charge,Budget.extra,fixedBudget,Plan.size]

theorem cost_id : fixedBudget.mean plan =
    exp 4.25 + 256*exp (-4.25) + 4.65*1.33978184628125 +
      1.33978184628125*50.59 + 14.94620374384200 := by
  rw [Budget.mean,charge_total]
  change _ + ∑' j, billSum j = _
  rw [billed_total,exp_neg]
  simp only [fixedBudget]
  ring

theorem cost_pos : 0 < fixedBudget.mean plan := by
  rw [cost_id]
  positivity

theorem cost_upper : fixedBudget.mean plan ≤ 162.72 := by
  have h₁ : exp 4.25 ≤ 70.11 := by
    apply exp_reduce (y := 1.30425) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]
  have h₂ : exp (-4.25) ≤ 0.014265 := by
    apply exp_reduce (y := 0.766728) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]
  rw [cost_id]
  linarith

end Economy

end GaussianTilts.Paper.Balanced.Wrapper
