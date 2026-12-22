module

public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open scoped MeasureTheory

variable {x q G α D ε : ℝ}

def factor (q G α : ℝ) := q*G^2/α

theorem log_lower (hx : 0 < x) (hu : x ≤ 1) : x ≤ 2*Real.log (1+x) := by
  have he := Real.log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [Real.log_inv] at he
  have hb : (1+x)⁻¹ ≤ 1 - x/2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+x)]
    nlinarith
  linarith

theorem clock_bound (hG : 0 < G) (ha : 0 < α) (hu : α ≤ G^2)
    (n : ℕ) (hn : factor q G α * D ≤ n) :
    q*D ≤ 2*n*Real.log (1+α*(G^2)⁻¹) := by
  have hx : 0 < α*(G^2)⁻¹ := by positivity
  have h₁ : α*(G^2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact hu
  have h₂ := mul_le_mul_of_nonneg_right hn hx.le
  rw [show factor q G α*D*(α*(G^2)⁻¹) = q*D by unfold factor; field_simp] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left (log_lower hx h₁) (Nat.cast_nonneg n)]

theorem length_sum (ha : 0 < α) (hu : α ≤ G^2) (hq : 2 ≤ q)
    (hD : 0 ≤ D) (he : 0 < ε) (he' : ε ≤ 1/2) :
    let r := factor q G α
    ((⌈r*D⌉₊+⌈r*Real.log (1/ε)⌉₊ : ℕ):ℝ)*164 ≤ 820*r*(D + Real.log (1/ε)) := by
  intro r
  have hr : 2 ≤ r := by
    unfold r factor
    rw [le_div_iff₀ ha]
    nlinarith
  have hl : 1/2 ≤ Real.log (1/ε) := by
    rw [one_div ε,Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos he]
  have hr' : 0 < r := by linarith
  have hl' : 0 < Real.log (1/ε) := by linarith
  rw [Nat.cast_add]
  have h₁ := Nat.ceil_lt_add_one (mul_nonneg hr'.le hD)
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg hr'.le hl'.le)
  have h₃ : 1 ≤ r*Real.log (1/ε) := by nlinarith
  linarith only [h₁,h₂,h₃,mul_nonneg hr'.le hD]

theorem finish_time (hq : 2 ≤ q) (he : 0 < ε) {a : ℝ}
    (h : q*Real.log (1/ε) ≤ a) : exp (-(a/q)) ≤ ε := by
  rw [← Real.le_log_iff_exp_le he,neg_le]
  rw [one_div,Real.log_inv,mul_comm] at h
  exact (le_div_iff₀ (by linarith : 0 < q)).mpr h

end GaussianTilts.Paper.Prox
