module
public import GaussianTilts.BalancedFiltered

@[expose] public section

/-! A rational schedule. The first twelve positive levels use the second power. Every later level uses the eighth power, with a price ratio of one sixth. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

namespace Economy

def threshold (j : ℕ) : ℝ :=
  if j < 12 then 1.134 + 0.013*j
  else 1.29 + 0.009/0.13 * (1 - 0.87^(j-12))

def charge : ℕ → ℝ
  | 0 => 1.265
  | j+1 => if j < 12 then 0.0374*(1/2)^j else 0.00000009*(1/6)^(j-12)

def plan : Plan where
  a := 1.36
  n := 240
  b := threshold
  W := charge
  pair := fun j => decide (j ≤ 12)

theorem head_threshold (j : ℕ) (hj : j ≤ 12) : plan.b j = 1.134 + 0.013*j := by
  rcases lt_or_eq_of_le hj with h|rfl
  · exact ite_eq_left h
  norm_num [plan,threshold]

theorem end_threshold (j : ℕ) :
    plan.b (j+12) = 1.29 + 0.009/0.13 * (1 - 0.87^j) := by
  simp only [plan,threshold,ite_eq_right (show ¬j+12 < 12 by omega),Nat.add_sub_cancel]

theorem threshold_range (j : ℕ) : 1.134 ≤ plan.b j ∧ plan.b j < plan.a := by
  change 1.134 ≤ plan.b j ∧ plan.b j < 1.36
  rcases le_total j 12 with h|h
  · rw [head_threshold j h]
    have hh : (j:ℝ) ≤ 12 := by exact_mod_cast h
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk,Nat.add_comm,end_threshold]
  have he : (0.87:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith [show 0 < (0.87:ℝ)^k by positivity]

theorem head_gap (j : ℕ) (hj : j < 12) : plan.gap j = 0.013 := by
  rw [Plan.gap,head_threshold _ hj,head_threshold _ hj.le]
  push_cast
  ring

theorem end_gap (j : ℕ) : plan.gap (j+12) = 0.009 * 0.87^j := by
  rw [Plan.gap,show j+12+1 = j+1+12 by omega,end_threshold,end_threshold,pow_succ]
  ring

theorem gaps (j : ℕ) : 0 < plan.gap j ∧ plan.gap j ≤ plan.b j ∧ plan.b j < plan.a := by
  have h : 0 < plan.gap j ∧ plan.gap j ≤ 0.013 := by
    rcases lt_or_ge j 12 with h|h
    · rw [head_gap j h]; norm_num
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,Nat.add_comm,end_gap]
    refine ⟨by positivity,?_⟩
    linarith [pow_le_one₀ (n := k) (by norm_num : (0:ℝ) ≤ 0.87) (by norm_num)]
  exact ⟨h.1,h.2.trans ((by norm_num : (0.013:ℝ) ≤ 1.134).trans (threshold_range j).1),
    (threshold_range j).2⟩

theorem threshold_limit : ∃ c < plan.a, Tendsto plan.b atTop (𝓝 c) := by
  refine ⟨1.29 + 0.009/0.13, by norm_num [plan], ?_⟩
  rw [← tendsto_add_atTop_iff_nat 12]
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.87) (by norm_num)
  have hh := ((he.const_sub 1).const_mul (0.009/0.13)).const_add 1.29
  simpa only [end_threshold,sub_zero,mul_one] using hh

theorem charge_head (j : ℕ) (h : j < 12) :
    plan.W (j+1) = 0.0374*(1/2)^j := by
  simp only [plan,charge,ite_eq_left h]

theorem charge_tail (j : ℕ) : plan.W (j+13) = 0.00000009*(1/6)^j := by
  rw [show j+13 = (j+12)+1 by omega]
  simp only [plan,charge,ite_eq_right (show ¬j+12 < 12 by omega),Nat.add_sub_cancel]

theorem charge_pos (j : ℕ) : 0 < plan.W j := by
  cases j with
  | zero => norm_num [plan,charge]
  | succ j =>
    simp only [plan,charge]
    split <;> positivity

theorem size_value (j : ℕ) : (plan.size j:ℝ) = 240 * 2^j := by
  simp only [plan,Plan.size,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]

theorem charge_sum : Summable plan.W := by
  rw [← summable_nat_add_iff 13]
  simp_rw [charge_tail]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem charge_square : Summable (fun j => (plan.size j:ℝ)^2 * plan.W j) := by
  rw [← summable_nat_add_iff 13]
  have he (j : ℕ) : (plan.size (j+13):ℝ)^2 * plan.W (j+13) =
      ((240*2^13)^2 * 0.00000009) * ((2^2:ℝ)*(1/6))^j := by
    rw [size_value,charge_tail,pow_add,mul_pow _ _ j,← pow_mul,Nat.mul_comm 2 j,pow_mul]
    ring
  simp only [he]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

end Economy

end GaussianTilts.Paper.Balanced.Wrapper
