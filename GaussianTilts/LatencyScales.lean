module

public import GaussianTilts.LatencyFactoryBound

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! Uniform scalar estimates for the finite-horizon recursion. The
dimension, height, and Lipschitz bound enter only through the lower
bound on the exponent parameter b. -/

def ticket (j : ℕ) := 1 / (((j:ℝ)+1)*(j+2))
def factor (j : ℕ) := 4 * (((j:ℝ)+1)*(j+2))

theorem ticket_pos (j : ℕ) : 0 < ticket j := by unfold ticket; positivity
theorem ticket_tel (j : ℕ) :
    ticket j = 1/((j:ℝ)+1) - 1/((j:ℝ)+2) := by unfold ticket; field_simp; ring
theorem ticket_sum : HasSum ticket 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (ticket_pos j).le)]
  have he (n : ℕ) : ∑ j ∈ Finset.range n, ticket j = 1 - 1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,ticket_tel, Nat.cast_add_one]
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      ring
  simp_rw [he]
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ht

instance : IsProbabilityMeasure (discrete ticket) :=
  discrete_prob (fun _ => (ticket_pos _).le) ticket_sum

theorem factor_ge (j : ℕ) : 1 ≤ factor j := by
  unfold factor
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]
theorem factor_ticket (j : ℕ) : ticket j * factor j = 4 := by
  unfold factor ticket
  field_simp

def blocks (j : ℕ) := size (factor j)
theorem blocks_pos (j : ℕ) : 0 < (blocks j : ℝ) := by
  have h : (10:ℝ)^5 * factor j ≤ (blocks j:ℝ) := Nat.le_ceil _
  linarith [factor_ge j]
theorem blocks_le (j : ℕ) : (blocks j : ℝ) ≤ 1000000*((j:ℝ)+1)^2 := by
  have h : (blocks j:ℝ) < (10:ℝ)^5 * factor j + 1 :=
    Nat.ceil_lt_add_one (by have := factor_ge j; positivity)
  unfold factor at h
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

def exponent (b : ℝ) (j : ℕ) := b*((j:ℝ)+1)^6
def allowance (b : ℝ) (i : ℕ) := b*(i:ℝ)^4 / 8
def priceCap (b : ℝ) (j : ℕ) := b*((j:ℝ)+1) / 10000000000
def unitCap (b : ℝ) (j : ℕ) := priceCap b j + 1/(blocks j:ℝ)

variable {b : ℝ}

theorem exp_ge (hb : 1000000000000 ≤ b) (j : ℕ) :
    1000000000000*((j:ℝ)+1)^2 ≤ exponent b j := by
  unfold exponent
  gcongr
  · simp
  · norm_num

theorem exp_ge' (hb : 1000000000000 ≤ b) (j : ℕ) :
    1000000000000*((j:ℝ)+1) ≤ exponent b j := by
  refine (le_trans ?_ (exp_ge hb j))
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem exp_large (hb : 1000000000000 ≤ b) (j : ℕ) :
    8 ≤ exponent b j := by linarith [exp_ge' hb j,Nat.cast_nonneg (α:=ℝ) j]

theorem exp_blocks (hb : 1000000000000 ≤ b) (j : ℕ) :
    100*(blocks j:ℝ) ≤ exponent b j := by
  linarith [exp_ge hb j,blocks_le j,Nat.cast_nonneg (α:=ℝ) (blocks j)]

theorem factory_small (hb : 1000000000000 ≤ b) (j : ℕ) :
    exp (-exponent b j) ≤ 1 / (100*(blocks j:ℝ)) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by have := blocks_pos j; positivity)
    (by linarith [exp_blocks hb j,add_one_le_exp (exponent b j)])

theorem exp_small (hb : 1000000000000 ≤ b) (j : ℕ) :
    exp (-exponent b j) ≤ chance j / 4 := by
  have h := xp_chance (j+2) (u:=-exponent b j) (by
    push_cast
    linarith [exp_ge' hb j,Nat.cast_nonneg (α:=ℝ) j])
  have w := (ENNReal.ofReal_le_ofReal_iff (chance_pos (j+2)).le).mp h
  refine w.trans_eq ?_
  unfold chance
  rw [show j+2+1 = j+1+2 by omega,pow_add]
  ring

theorem allow_mono (hb : 1000000000000 ≤ b) : Monotone (allowance b) := by
  have h : 0 ≤ b := by linarith
  intro i j hij
  unfold allowance
  gcongr

theorem allow_large (hb : 1000000000000 ≤ b) (j : ℕ) :
    1 ≤ allowance b (j+1) := by
  have h := mul_le_mul hb (one_le_pow₀ (show (1:ℝ) ≤ (↑(j+1:ℕ):ℝ) by simp) (n:=4))
    zero_le_one (by linarith)
  unfold allowance
  linarith

theorem allow_le (hb : 1000000000000 ≤ b) (j : ℕ) :
    allowance b (j+1) ≤ exponent b j / 8 := by
  have h : 0 ≤ b := by linarith
  unfold allowance exponent
  rw [Nat.cast_add_one]
  gcongr
  · simp
  · norm_num

theorem per_block (hb : 1000000000000 ≤ b) (j : ℕ) :
    blocks j * unitCap b j + 1 ≤ allowance b (j+1) := by
  have h : 0 ≤ b := by linarith
  have p := blocks_pos j
  have u := mul_le_mul_of_nonneg_right (blocks_le j)
    (show 0 ≤ b*((j:ℝ)+1)/10000000000 by positivity)
  have v : b*((j:ℝ)+1)^3 ≤ b*((j:ℝ)+1)^4 := by gcongr <;> simp
  have w : 1000000000000 ≤ b*((j:ℝ)+1)^3 := by
    exact hb.trans (le_mul_of_one_le_right h (one_le_pow₀ (by simp)))
  unfold unitCap priceCap allowance
  rw [mul_add,mul_div_cancel₀ _ p.ne',Nat.cast_add_one]
  linarith

theorem unit_bound (hb : 1000000000000 ≤ b) (j : ℕ) :
    1 + exp (-exponent b j + (exponent b j/8 + exponent b j/2)) ≤ exp (1/(blocks j:ℝ)) := by
  have h := exp_blocks hb j
  have p := blocks_pos j
  have a : exp (-exponent b j + (exponent b j / 8 + exponent b j / 2)) ≤ 1/(blocks j:ℝ) := by
    rw [show -exponent b j + (exponent b j / 8 + exponent b j / 2) =
      -(3 * exponent b j / 8) by ring, exp_neg,← one_div]
    exact one_div_le_one_div_of_le p
      (by linarith [add_one_le_exp (3*exponent b j/8)])
  linarith [add_one_le_exp (1/(blocks j:ℝ))]

theorem final_bound (hb : 1000000000000 ≤ b) (j : ℕ) :
    -exponent b j + (priceCap b j + (allowance b j + allowance b (j+1))) ≤ -((j:ℝ)+1) := by
  unfold priceCap
  have h : b*((j:ℝ)+1) ≤ exponent b j := by
    have a : 0 ≤ b := by linarith
    unfold exponent
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by simp) (by decide : (6:ℕ) ≠ 0)) a
  linarith [exp_ge' hb j, allow_le hb j,allow_mono hb (Nat.le_succ j),
    Nat.cast_nonneg (α:=ℝ) j]

end GaussianTilts.Latency.Bounded
