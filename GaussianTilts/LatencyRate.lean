module

public import GaussianTilts.LatencyAssemble

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Bounded (square_ge)
open Assemble (reserve)

namespace Rate
variable {B L C c η : ℝ}

def base (c η : ℝ) := min 1 (min (c/2) (η/2))
def v (c η L : ℝ) := base c η / (max 1 L)^2
def coefficient (B C c η : ℝ) := B+C+5+12/base c η
def exponent (K L : ℝ) := 1 / exp (K*(1+L^2))

theorem base_pos (hc : 0 < c) (hη : 0 < η) : 0 < base c η := by unfold base; positivity

theorem pos (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) :
    0 < coefficient B C c η := by
  have := base_pos hc hη
  unfold coefficient
  positivity

theorem v_valid (hc : 0 < c) (hη : 0 < η) (L : ℝ) :
    0 < v c η L ∧ v c η L ≤ 1 ∧ 2*v c η L ≤ c ∧ 2*v c η L ≤ η/(max 1 L)^2 := by
  have hs := square_ge L
  have hs' := zero_lt_one.trans_le hs
  have h := base_pos hc hη
  have hle : v c η L ≤ base c η := div_le_self h.le hs
  have h₁ : base c η ≤ c/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : base c η ≤ η/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨div_pos h hs',hle.trans (min_le_left _ _),by linarith,?_⟩
  rw [v,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hs'.le

theorem square_upper (L : ℝ) : (max 1 L)^2 ≤ 1+L^2 := by
  rcases le_total L 1 with h|h
  · rw [max_eq_left h,one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left zero_le_one

theorem overhead (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) (L : ℝ) :
    (12/base c η)*(max 1 L)^2*exp ((B+C+4)*(max 1 L)^2) ≤
      exp (coefficient B C c η*(1+L^2)) := by
  let s := (max 1 L)^2
  let a := 12/base c η
  have hρ := base_pos hc hη
  have hs : 1 ≤ s := square_ge L
  have ha : 0 < a := by unfold a; positivity
  calc
    _ ≤ exp a * exp s * exp ((B+C+4)*s) := by
      have he : ∀ x, x ≤ exp x := fun x => by linarith [add_one_le_exp x]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (he a) (he s) (zero_le_one.trans hs) (exp_pos _).le) (exp_pos _).le
    _ = exp (a+s+(B+C+4)*s) := by rw [exp_add,exp_add]
    _ ≤ exp (coefficient B C c η*s) := by
      apply exp_le_exp.mpr
      change a+s+(B+C+4)*s ≤ (B+C+5+a)*s
      nlinarith
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (square_upper L) (pos hB hC hc hη).le)

theorem absorb (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) (L : ℝ) :
    2*exponent (coefficient B C c η) L * exp ((C+4)*(max 1 L)^2) * reserve B L ≤ v c η L := by
  let s := (max 1 L)^2
  let K := coefficient B C c η
  have hρ := base_pos hc hη
  have hs : 1 ≤ s := square_ge L
  have hs' := zero_lt_one.trans_le hs
  have he : 1 ≤ exp (B*s) := one_le_exp (mul_pos hB hs').le
  have hd : reserve B L ≤ 6 * exp (B*s) := by
    change exp (B*s) + 5 ≤ _
    linarith
  rw [v,le_div_iff₀ hs']
  calc
    _ ≤ 2*exponent K L*exp ((C+4)*s)*(6*exp (B*s))*s := by
      unfold exponent
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hs'.le
    _ = base c η * ((12/base c η)*s*exp ((B+C+4)*s)/exp (K*(1+L^2))) := by
      rw [exponent,show (B+C+4)*s = (C+4)*s + B*s by ring,exp_add]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right hρ.le
      ((div_le_one (exp_pos _)).mpr (overhead hB hC hc hη L))

theorem smaller (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) (L : ℝ) :
    exponent (coefficient B C c η) L ≤ v c η L := by
  have hM : 1 ≤ exp ((C+4)*(max 1 L)^2) := one_le_exp (by positivity)
  have hD : 1 ≤ reserve B L := by unfold reserve; linarith [exp_pos (B*(max 1 L)^2)]
  have h : 0 ≤ exponent (coefficient B C c η) L := by unfold exponent; positivity
  exact ((le_mul_of_one_le_left h (by norm_num : (1:ℝ) ≤ 2)).trans
    ((le_mul_of_one_le_right (by positivity) hM).trans
      (le_mul_of_one_le_right (by positivity) hD))).trans (absorb hB hC hc hη L)

end Rate

end GaussianTilts.Latency
