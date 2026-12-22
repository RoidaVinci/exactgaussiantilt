module

public import GaussianTilts.MissWordWidth

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {d B n : ℕ} {ε L K : ℝ}

theorem budget_log (hL : 0 ≤ L) (hB : B = max 1 ⌈L^2⌉₊) :
    Real.log (1+B:ℝ) ≤ 1 + 2*Real.log (1+L) := by
  have hb : (B:ℝ) ≤ 1+L^2 := by
    rw [hB,Nat.cast_max,Nat.cast_one]
    exact max_le (by nlinarith) ((Nat.ceil_lt_add_one (sq_nonneg L)).le.trans (by linarith))
  have h₁ : 1+(B:ℝ) ≤ 2*(1+L)^2 := by nlinarith
  have hl := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast at hl
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem logs_nonneg (hL : 0 ≤ L) (he : 0 < ε) (hu : ε ≤ 1/2) (d : ℕ) :
    0 ≤ Real.log (d+1:ℝ) ∧ 0 ≤ Real.log (1+L) ∧ 0 ≤ Real.log (1/ε) :=
  ⟨Real.log_nonneg (by simp),Real.log_nonneg (by linarith),
    Real.log_nonneg ((one_le_div he).mpr (by linarith))⟩

theorem size_log (hL : 0 ≤ L) (hB : B = max 1 ⌈L^2⌉₊)
    (he : 0 < ε) (hu : ε ≤ 1/2) (d : ℕ) :
    Real.log (size d B ε) ≤ 2 * externalSize d L ε := by
  obtain ⟨h₁,h₂,h₃⟩ := logs_nonneg hL he hu d
  rw [size,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),externalSize]
  linarith [budget_log hL hB]

theorem whole_log (hL : 0 ≤ L) (hB : B = max 1 ⌈L^2⌉₊)
    (he : 0 < ε) (hu : ε ≤ 1/2) (d : ℕ) :
    (whole d B ε : ℝ) ≤ 64*externalSize d L ε := by
  have hs := (size_bounds he hu d B).1
  have hl : 0 ≤ Real.log (32*size d B ε ^ 2) :=
    Real.log_nonneg (by linarith [one_le_pow₀ (n := 2) hs])
  have hp : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh : 1 ≤ externalSize d L ε := by
    obtain ⟨h₁,h₂,h₃⟩ := logs_nonneg hL he hu d
    unfold externalSize
    linarith
  refine le_trans (Nat.ceil_lt_add_one (div_nonneg hl (by linarith : 0 ≤ Real.log 2))).le ?_
  refine le_trans (add_le_add_left (div_le_div_of_nonneg_left hl (by norm_num) hp) 1) ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    show (32:ℝ) = (2:ℝ)^5 by norm_num, Real.log_pow]
  push_cast
  linarith [size_log hL hB he hu d,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem fraction_log (hL : 0 ≤ L) (hB : B = max 1 ⌈L^2⌉₊) (hd : 0 < d)
    (he : 0 < ε) (hu : ε ≤ 1/2) :
    1+Real.log d+Real.log (1+√(B:ℝ))+Real.log (1/(ε/2)) ≤ 3*externalSize d L ε := by
  have h₁ := Real.log_le_log (by positivity : 0 < (d:ℝ)) (show (d:ℝ) ≤ d+1 by linarith)
  have h₂ := Real.log_le_log (by positivity : 0 < 1+√(B:ℝ)) (add_le_add_right (sqrt_le B) 1)
  have h₃ : Real.log (1/(ε/2)) = Real.log 2 + Real.log (1/ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  obtain ⟨h₄,h₅,h₆⟩ := logs_nonneg hL he hu d
  unfold externalSize
  linarith [budget_log hL hB,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem word_log (hK : 0 < K) (hd : 0 < d) (he : 0 < ε) (hu : ε ≤ 1/2)
    (hn : (n:ℝ) ≤ K*(1+Real.log d+Real.log (1+√(B:ℝ))+Real.log (1/(ε/2))))
    (hL : 0 ≤ L) (hB : B = max 1 ⌈L^2⌉₊) :
    (↑(whole d B ε+n:ℕ):ℝ) ≤ (64+3*K)*externalSize d L ε := by
  rw [Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (fraction_log hL hB hd he hu) hK.le,
    whole_log hL hB he hu d]

end GaussianTilts.Miss.Word
