module

public import GaussianTilts.GridCorollary

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Grid

/-! A concrete choice of one dyadic mesh for both coordinates and
replies. We count fractional bits, with unrestricted integer parts. -/

variable {d : ℕ} {L c ε : ℝ}

def coefficient (c : ℝ) := max 4 (1/c)
def publicBudget (L : ℝ) := (⌈L^2⌉₊ : ℝ)
def modulus (d : ℕ) (L : ℝ) := (1+(d:ℝ))^3 * (1+publicBudget L)^6
def padding (d : ℕ) (L : ℝ) := (1+L)*(1+(d:ℝ))
def height (d : ℕ) (L ε c : ℝ) := coefficient c * (1/ε) * modulus d L * padding d L
def bits (d : ℕ) (L ε c : ℝ) := ⌈Real.log (height d L ε c) / Real.log 2⌉₊
def mesh (n : ℕ) := 1 / (2:ℝ)^n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem coefficient_ge (c : ℝ) : 4 ≤ coefficient c := le_max_left _ _
theorem coefficient_pos (c : ℝ) : 0 < coefficient c := lt_of_lt_of_le (by norm_num) (coefficient_ge c)
theorem publicBudget_ge (L : ℝ) : L^2 ≤ publicBudget L := Nat.le_ceil _
theorem publicBudget_nonneg (L : ℝ) : 0 ≤ publicBudget L := (sq_nonneg _).trans (publicBudget_ge L)

theorem modulus_ge (d : ℕ) (L : ℝ) : 1 ≤ modulus d L :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
    (one_le_pow₀ (le_add_of_nonneg_right (publicBudget_nonneg _)))

theorem padding_ge (d : ℕ) (hL : 0 ≤ L) : 1 ≤ padding d L :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hL) (by simp)

theorem height_ge (d : ℕ) (hL : 0 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1) (c : ℝ) :
    1 ≤ height d L ε c :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 4).trans (coefficient_ge c))
        ((one_le_div hε).mpr hε'))
      (modulus_ge d L)) (padding_ge d hL)

theorem power_ge (d : ℕ) (hL : 0 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1) (c : ℝ) :
    height d L ε c ≤ (2:ℝ)^(bits d L ε c) := by
  have hp := zero_lt_one.trans_le (height_ge d hL hε hε' c)
  rw [← Real.log_le_log_iff hp (by positivity),Real.log_pow,mul_comm]
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_iff₀' h₂).mp (Nat.le_ceil _)

theorem budget_bound (d : ℕ) (hL : 0 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1) (c : ℝ) :
    let a := mesh (bits d L ε c)
    gridBudget d L a a ≤ ε / (coefficient c * modulus d L) := by
  have hp := coefficient_pos c
  have hm := zero_lt_one.trans_le (modulus_ge d L)
  have hd : √(d:ℝ) ≤ 1+(d:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hpad : 1 + L*√(d:ℝ) ≤ padding d L := by
    unfold padding
    nlinarith [mul_le_mul_of_nonneg_left hd hL]
  let n := bits d L ε c
  calc
    gridBudget d L (mesh n) (mesh n) = (1 + L*√(d:ℝ)) / (2:ℝ)^n := by
      unfold gridBudget mesh
      ring
    _ ≤ padding d L / (2:ℝ)^n := div_le_div_of_nonneg_right hpad (by positivity)
    _ ≤ padding d L / height d L ε c :=
      div_le_div_of_nonneg_left (zero_le_one.trans (padding_ge d hL))
        (zero_lt_one.trans_le (height_ge d hL hε hε' c)) (power_ge d hL hε hε' c)
    _ = _ := by
      have h₀ := zero_lt_one.trans_le (padding_ge d hL)
      unfold height
      field_simp

theorem bit_conditions (d : ℕ) (hL : 0 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 < c) :
    let a := mesh (bits d L ε c)
    gridBudget d L a a ≤ tolerance d (publicBudget L) c ∧
    Real.exp (2 * gridBudget d L a a) - 1 ≤ ε := by
  have hp := coefficient_pos c
  have hm := zero_lt_one.trans_le (modulus_ge d L)
  have hb := budget_bound d hL hε hε' c
  constructor
  · refine hb.trans ?_
    change ε / (coefficient c * modulus d L) ≤ c / modulus d L
    rw [← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (hε'.trans ?_)) hm.le
    exact (div_le_iff₀' hc).mp (le_max_right _ _)
  · refine error_at_most hε.le (hb.trans ?_)
    have h₀ : 4 ≤ coefficient c * modulus d L :=
      (coefficient_ge c).trans (le_mul_of_one_le_right hp.le (modulus_ge d L))
    refine (div_le_div_of_nonneg_left hε.le (by norm_num) h₀).trans ?_
    have h₁ : ε / (1+ε) ≤ Real.log (1+ε) := by
      rw [show ε / (1+ε) = 1 - (1+ε)⁻¹ by field_simp; ring]
      exact Real.one_sub_inv_le_log_of_pos (by positivity)
    have h₂ : ε/2 ≤ ε/(1+ε) :=
      div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
    linarith

end GaussianTilts.Grid
