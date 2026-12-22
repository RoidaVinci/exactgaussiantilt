module

public import GaussianTilts.MissWordRun

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {d B : ℕ} {ε L K : ℝ}

/-- A common envelope for the signed input, reply and output ranges. -/
def size (d B : ℕ) (ε : ℝ) := (d+1:ℝ)*(1+B)*(1/ε)
def whole (d B : ℕ) (ε : ℝ) :=
  ⌈Real.log (32*size d B ε ^ 2) / Real.log 2⌉₊

theorem size_bounds (he : 0 < ε) (hu : ε ≤ 1/2) (d B : ℕ) :
    1 ≤ size d B ε ∧ (B:ℝ)*d ≤ size d B ε ∧
      (radius d B ε : ℝ) ≤ 8*size d B ε := by
  have h₁ : (1:ℝ) ≤ 1/ε := (one_le_div he).mpr (by linarith)
  have h₂ : 1 ≤ (d+1:ℝ)*(1+B) := by
    exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have h₃ : (d+1:ℝ)*(1+B) ≤ size d B ε := le_mul_of_one_le_right (by positivity) h₁
  have h₄ : 1/ε ≤ size d B ε := le_mul_of_one_le_left (by positivity) h₂
  have hs := h₂.trans h₃
  refine ⟨hs,by nlinarith,?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4/ε)
  unfold radius
  push_cast
  have h₅ : 4/ε ≤ 4*size d B ε := by rw [show 4/ε = 4*(1/ε) by ring]; gcongr
  nlinarith [(Nat.cast_nonneg (α := ℝ) (B*d))]

theorem whole_capacity (he : 0 < ε) (hu : ε ≤ 1/2) (d B : ℕ) :
    32*size d B ε ^ 2 ≤ (2:ℝ)^whole d B ε := by
  have hs := (size_bounds he hu d B).1
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
  exact (div_le_iff₀ hp).mp (Nat.le_ceil _)

theorem signed_capacity (he : 0 < ε) (hu : ε ≤ 1/2) (d B : ℕ) :
    2*replyRange d B (radius d B ε)+1 ≤ 2^whole d B ε ∧
      2*(radius d B ε+1)+1 ≤ 2^whole d B ε := by
  obtain ⟨hs,hb,hr⟩ := size_bounds he hu d B
  have hw := whole_capacity he hu d B
  have hp := mul_le_mul hb hr (Nat.cast_nonneg _) (by linarith)
  have hs' := one_le_pow₀ (n := 2) hs
  have h₁ : 2*(replyRange d B (radius d B ε):ℝ)+1 ≤ (2:ℝ)^whole d B ε := by
    unfold replyRange
    push_cast
    nlinarith
  have h₂ : 2*((radius d B ε:ℝ)+1)+1 ≤ (2:ℝ)^whole d B ε := by
    nlinarith
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem includes_fraction {u a : ℕ} (h : 2*u+1 ≤ 2^a) (n : ℕ) :
    2*(u*2^n)+1 ≤ 2^(a+n) := by
  rw [pow_add]
  have he : 1 ≤ 2^n := one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2)
  nlinarith [Nat.mul_le_mul_right (2^n) h]

theorem all_capacities (he : 0 < ε) (hu : ε ≤ 1/2) (d B n : ℕ) :
    let u := radius d B ε
    let w := whole d B ε+n
    2*(u*2^n)+1 ≤ 2^w ∧ 2*(replyRange d B u*2^n)+1 ≤ 2^w ∧
      ∀ b : ℕ, 2*((u+1)*2^b)+1 ≤ 2^(w+b) := by
  intro u w
  obtain ⟨h₁,h₂⟩ := signed_capacity he hu d B
  exact ⟨includes_fraction (by omega : 2*u+1 ≤ 2^whole d B ε) _,
    includes_fraction h₁ _,fun b => (includes_fraction h₂ b).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold w; omega))⟩

end GaussianTilts.Miss.Word
