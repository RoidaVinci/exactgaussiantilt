module

public import GaussianTilts.BalancedMoment
public import GaussianTilts.BalancedIncrement

@[expose] public section

/-! Sharp pointwise envelope in Lemma 18 for any admissible block
size, threshold, increment and even power. -/

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m k p : ℕ} {a b T Δ A : ℝ} {Y S : Block m}

def envelopeFactor (b Δ : ℝ) (p : ℕ) :=
  ((p:ℝ)-1)^(p-1) / ((p:ℝ)^p*(2*Δ)^(p-1)) / (4*b)

theorem envelopeFactor_pos (hp : 1 < p) (hb : 0 < b) (hΔ : 0 < Δ) :
    0 < envelopeFactor b Δ p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp
  unfold envelopeFactor
  positivity

theorem price_pos (hm : 0 < m) (hk : 0 < k) (a : ℝ) (hb : 0 < b) (hΔ : 0 < Δ) :
    0 < price a b Δ m k := by
  have hd := Nat.doubleFactorial_pos (2*k-1)
  have h : (1:ℝ) < (↑(2*k:ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2*k)
  dsimp only [price]
  positivity

theorem price_filter (a : ℝ) (hp : 0 < p) :
    exp (a-p) * filterConstant a p = ((p:ℝ)^p)⁻¹ := by
  have he : exp (p:ℝ) = exp 1 ^ p := by simp
  rw [filterConstant, ← mul_assoc, ← exp_add, show a - p + -a = -(p:ℝ) by ring,
    exp_neg, he, div_pow]
  field_simp

theorem price_density (a b Δ : ℝ) (hk : 0 < k) (Y : Block m) :
    price a b Δ m k * retainedDensity a k Y =
      envelopeFactor b Δ (2*k) * momentBound k Y := by
  have hh := price_filter a (show 0 < 2*k by omega)
  dsimp only [price, retainedDensity, momentBound, envelopeFactor]
  simp only [div_eq_mul_inv, mul_inv]
  rw [← hh]
  ring

theorem increment_power (hp : 1 < p) (hb : 0 < b) (hΔ : 0 < Δ) (hle : Δ ≤ b)
    (hY : ∀ i t, 0 ≤ Y i t) (hA : previous b Y ≤ A) :
    increment b Δ A Y ≤ envelopeFactor b Δ p * spread Y^p := by
  apply (increment_le hb hΔ hle hY hA).trans
  rw [envelopeFactor,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (excess_power hp (by positivity) (abs_nonneg _)) (by positivity)

theorem increment_envelope (hm : 0 < m) (hk : 0 < k) (a : ℝ) (hb : 0 < b) (hΔ : 0 < Δ)
    (hle : Δ ≤ b) (hY : ∀ i t, 0 ≤ Y i t) (hA : previous b Y ≤ A) :
    increment b Δ A Y ≤ price a b Δ m k * orientation (2*k) Y * retainedDensity a k Y := by
  have hp : 1 < 2*k := by omega
  apply (increment_power hp hb hΔ hle hY hA).trans
  rw [← moment_cancel, mul_left_comm, mul_comm (price _ _ _ _ _), mul_assoc, price_density a b Δ hk]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sharp_moment hm k Y) (envelopeFactor_pos hp hb hΔ).le)
    (orientation_nonneg _ _)

theorem zero_orientation (hp : 1 < p) (hb : 0 < b) (hΔ : 0 < Δ) (hle : Δ ≤ b)
    (hY : ∀ i t, 0 ≤ Y i t) (hm : moment p Y = 0) (σ : Fin m → Bool) :
    orientation p (turn σ Y) = 0 ∧
      ∀ A', previous b (turn σ Y) ≤ A' → increment b Δ A' (turn σ Y) = 0 := by
  have hz := moment_zero hm σ
  refine ⟨by rw [orientation,hz,zero_div],fun A' hA => ?_⟩
  have hh := increment_power hp hb hΔ hle (Y := turn σ Y) (fun i _ => hY i _) hA
  rw [hz,mul_zero] at hh
  exact hh.antisymm (le_max_right _ _)

theorem positive_envelope : PositiveEnvelope := by
  intro m k hm hk a T b Δ A S hT hb hΔ hle hS
  dsimp only
  intro hA
  let Y := rewards a T S
  have hY (i t) : 0 ≤ Y i t := reward_nn _ _ _
  have h₁ := increment_envelope hm hk a hb hΔ hle hY hA
  have h₂ := retainedDensity_le hm a hk hT hS
  refine ⟨h₁,h₂,h₁.trans ?_,?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg (price_pos hm hk a hb hΔ).le
      (orientation_nonneg _ _))
  · rcases eq_or_ne (moment (2*k) Y) 0 with h|h
    · exact Or.inr (zero_orientation (by omega : 1 < 2*k) hb hΔ hle hY h)
    · exact Or.inl (orientation_mean h)

end GaussianTilts.Paper.Balanced
