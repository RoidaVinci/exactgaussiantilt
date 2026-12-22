module

public import GaussianTilts.ScheduleModel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Schedule

/-! One precision constant controls every local scale on a grid, the unit
base case and the normalizer. -/

def precision (N : ℕ) (cu : ℝ) : ℝ :=
  min (cu/64) (1/(1000000000000*(N:ℝ)^2))

variable {B ξ c cu : ℝ} {d N n : ℕ}

theorem precision_pos (hN : 1 ≤ N) (hu : 0 < cu) : 0 < precision N cu := by
  unfold precision
  positivity

theorem precision_le_unit (N : ℕ) (cu : ℝ) : precision N cu ≤ cu/64 := min_le_left _ _

theorem precision_le_one (hN : 1 ≤ N) (cu : ℝ) : precision N cu ≤ 1 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine (min_le_right _ _).trans ((div_le_one (by positivity)).mpr ?_)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN')

theorem precision_step (hN : 1 ≤ N) (hB : 0 ≤ B)
    (ht : ξ ≤ tolerance d B (precision N cu))
    (hn : 1 ≤ n) (h : (n:ℝ) ≤ N*(1+B)^2) :
    ξ ≤ Local.tol d (1/√(n:ℝ)) ∧ ξ ≤ 1/(n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (1:ℝ) ≤ 1+d := by simp
  have hB' : 1 ≤ 1+B := by linarith
  have hsq : (n:ℝ)^2 ≤ (N:ℝ)^2*(1+B)^6 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans ?_
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB' (by decide)) (by positivity)
  have hξ : ξ ≤ 1/((n:ℝ)^2*(1000000000000*(1+(d:ℝ))^2)) := by
    apply ht.trans
    unfold tolerance precision
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc
      _ ≤ ((N:ℝ)^2*(1+B)^6)*(1000000000000*(1+(d:ℝ))^3) := by
        exact mul_le_mul hsq
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide)) (by norm_num))
          (by positivity) (by positivity)
      _ = _ := by ac_rfl
  constructor
  · have h1 : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ hn' (by decide)
    have h2 : √(n:ℝ) ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, h1⟩
    unfold Local.tol
    rw [div_div]
    exact hξ.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity)))
  · refine hξ.trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd))

theorem precision_small (hN : 1 ≤ N) (hu : 0 < cu) (hB : 0 ≤ B)
    (ht : ξ ≤ tolerance d B (precision N cu)) : Small d B ξ cu := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hd : (1:ℝ) ≤ 1+d := by simp
  have hB' : 1 ≤ 1+B := by linarith
  have hh : ((1:ℕ):ℝ) ≤ N*(1+B)^2 := by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hN' (one_le_pow₀ hB')
  obtain ⟨h₁,h₂⟩ := precision_step hN hB ht le_rfl hh
  refine ⟨by simpa using h₁, ?_, ?_, by simpa using h₂⟩
  · rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact ht.trans (div_le_div₀ zero_le_one (precision_le_one hN cu) (by positivity)
      ((le_self_pow₀ hB' (show 6 ≠ (0:ℕ) by decide)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd))))
  · apply ht.trans
    unfold tolerance
    calc
      _ ≤ (cu/64) / ((1+(d:ℝ))^3*1) := div_le_div₀ (by positivity)
        (precision_le_unit N cu) (by positivity)
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hB') (by positivity))
      _ = _ := by rw [div_div]; norm_num; ring

end GaussianTilts.Schedule
