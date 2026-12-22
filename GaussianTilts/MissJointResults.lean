module

public import GaussianTilts.MissJointThreshold

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

theorem remove_power {k n : ℕ} {q ε : ℝ} (hk : 1 ≤ k) (hq : 0 ≤ q)
    (he : ε ≤ Real.exp (-(15*Real.log 2)*k))
    (hn : (1/(2:ℝ)^14)^k - ε ≤ (2*n*q)^k) :
    1/(2:ℝ)^16 ≤ n*q := by
  have he' : ε ≤ (1/(2:ℝ)^15)^k := by
    rw [Real.exp_mul_natCast,Real.exp_neg,
      show 15 * Real.log 2 = Real.log ((2:ℝ)^15) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity),← one_div] at he
    exact he
  have hh : 2 * (1/(2:ℝ)^15)^k ≤ (1/(2:ℝ)^14)^k := by
    have hp : (2:ℝ) ≤ 2^k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    exact (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (1/2^15)^k)).trans
      (by rw [← mul_pow]; norm_num)
  have h₁ : 1/(2:ℝ)^15 ≤ 2*n*q :=
    le_of_pow_le_pow_left₀ (n := k) (by omega) (by positivity) (by linarith)
  linarith

end GaussianTilts.Miss.Joint

namespace GaussianTilts.Paper
open Miss.Joint

/-- A uniform deterministic cap must grow with both the Gaussian tilt
and the requested accuracy. This includes the stated absolute constants. -/
theorem jointLower : JointLowerClaim := by
  intro n k L ε hL hk hu he hf
  have hp := remove_power hk (tail_pos _).le he
    (threshold_limit hk hL hf (height_pos hL hk) (height_small hL hk)
      (height_mass hL hk hu))
  have hl := scaled_tail hL hk
  calc
    _ = (1/(2:ℝ)^16) * ((1+L)*Real.exp ((height k L)^2/2)) := by
      rw [height_exp hL hk]
      ring
    _ ≤ n * tail (height k L) * ((1+L)*Real.exp ((height k L)^2/2)) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg (by linarith) (Real.exp_pos _).le)
    _ = n * ((1+L)*Real.exp ((height k L)^2/2)*tail (height k L)) := by ring
    _ ≤ n := mul_le_of_le_one_right (by positivity) hl

end GaussianTilts.Paper
