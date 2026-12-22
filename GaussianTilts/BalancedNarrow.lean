module

public import GaussianTilts.BalancedScales

@[expose] public section

/-! Kernel-checked rational enclosures for small exponentials.
Range reduction to the sixteenth part keeps every Taylor test short. -/

open Real Finset
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

def polynomial (x : ℝ) :=
  (∑ i ∈ range 10, x ^ i / i.factorial) + |x| ^ 10 * (11 / (3628800 * 10))

theorem polynomial_upper {x : ℝ} (hx : |x| ≤ 1) : exp x ≤ polynomial x := by
  have h := (abs_le.mp (Real.exp_bound hx (show 0 < 10 by decide))).2
  rw [sub_le_iff_le_add',show Nat.factorial 10 = 3628800 by decide] at h
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at h
  exact h.trans_eq (by unfold polynomial; ring)

theorem exp_reduce {x y b : ℝ} (hx : |x / 16| ≤ 1) (hy : polynomial (x/16) ≤ y)
    (hb : y^16 ≤ b) : exp x ≤ b := by
  have he : exp x = exp (x/16)^16 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact (pow_le_pow_left₀ (exp_pos _).le ((polynomial_upper hx).trans hy) _).trans hb

theorem exp_coefficient {x y b a : ℝ} (hx : |x/16| ≤ 1) (hy : polynomial (x/16) ≤ y)
    (ha : 0 ≤ a) (hb : a*y^16 ≤ b) : a * exp x ≤ b :=
  (mul_le_mul_of_nonneg_left (exp_reduce hx hy le_rfl) ha).trans hb

theorem exp_continue : exp (-2.205) ≤ 0.2 := by
  apply exp_reduce (y := 0.88) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]

theorem exp_initial : exp (-3.38) ≤ 0.035 := by
  apply exp_reduce (y := 0.8097) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]

theorem initial_plain : 1.5 ≤ log 4.5 := by
  rw [le_log_iff_exp_le (by norm_num)]
  apply exp_reduce (y := 1.0983) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]

theorem initial_mass : -6.572 ≤ log 0.0014 := by
  rw [le_log_iff_exp_le (by norm_num)]
  apply exp_reduce (y := 0.66316) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]

theorem exp_split_small : exp 0.297 ≤ 1.346 := by
  apply exp_reduce (y := 1.01874) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]

theorem exp_split_large : exp 1.357 ≤ 3.886 := by
  apply exp_reduce (y := 1.08852) <;> norm_num [polynomial,sum_range_succ,Nat.factorial]

end GaussianTilts.Paper.Balanced.Arc
