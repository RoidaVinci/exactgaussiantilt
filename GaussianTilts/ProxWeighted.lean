module

public import GaussianTilts.ProxModel
public import GaussianTilts.GaussianLog

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open Interpolation

variable {d : ℕ}

def offset (T : Test d) (a : ℝ) : Test d where
  f x := T x - a
  K := T.K
  A := T.A + |a|
  lip := by simpa using T.lip.sub (LipschitzWith.const a)
  bound x := (abs_sub _ _).trans (add_le_add (T.bound x) le_rfl)

def mult (T S : Test d) : Test d where
  f := T.f * S.f
  K := (T.A * S.K + S.A * T.K).toNNReal
  A := T.A*S.A
  bound x := (abs_mul _ _).trans_le
    (mul_le_mul (T.bound x) (S.bound x) (abs_nonneg _) T.nonneg)
  lip := by
    have ht := T.nonneg
    have hs := S.nonneg
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,Pi.mul_apply,Pi.mul_apply,
      show T x * S x - T y * S y = T x * (S x-S y) + S y * (T x-T y) by ring,
      add_mul,mul_assoc,mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, ← Real.dist_eq]
      exact mul_le_mul (T.bound x) (S.lip.dist_le_mul x y) dist_nonneg ht
    · rw [abs_mul, ← Real.dist_eq]
      exact mul_le_mul (S.bound y) (T.lip.dist_le_mul x y) dist_nonneg hs

theorem test_bm (T : Test d) : BM T.f := ⟨T.measurable,T.A,T.bound⟩

def energy (v : E d → ℝ) (x : E d) := ‖fderiv ℝ v x‖^2

theorem energy_bm (T : Test d) : BM (energy T.f) := by
  refine ⟨(measurable_fderiv ℝ T.f).norm.pow_const _,(T.K:ℝ)^2,fun x => ?_⟩
  rw [energy,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.fd_le _) _

def half (H : Test d) := H.expTest (1/2)
def weighted (T H : Test d) (a : ℝ) := mult (offset T a) (half H)

theorem half_square (H : Test d) (x : E d) : (half H x)^2 = exp (H x) := by
  change exp (1/2 * H x)^2 = _
  rw [sq, ← Real.exp_add]
  ring_nf

theorem weighted_square (T H : Test d) (a : ℝ) (x : E d) :
    (weighted T H a x)^2 = exp (H x) * (T x-a)^2 := by
  change ((T x-a)*half H x)^2 = _
  rw [mul_pow,half_square,mul_comm]

theorem weighted_gradient (T H : Test d) (hu : H.K = 1) (a : ℝ) :
    ∀ᵐ x ∂gaussian d, energy (weighted T H a).f x ≤
      2*(exp (H x) * energy T.f x) + (weighted T H a x)^2/2 := by
  filter_upwards [T.diff,H.diff,(half H).diff] with x ht hh hs
  have h₀ : 0 < half H x := Real.exp_pos _
  have h₁ : ‖fderiv ℝ (half H).f x‖ ≤ half H x * (1/2) := by
    have h₂ := expTest_fd_le H (show (0:ℝ) ≤ 1/2 by norm_num) hh
    rw [hu,NNReal.coe_one,mul_one] at h₂
    exact h₂
  have h₂ : ‖fderiv ℝ (weighted T H a).f x‖ ≤
      |T x-a| * (half H x * (1/2)) + half H x * ‖fderiv ℝ T.f x‖ := by
    change ‖fderiv ℝ ((fun z => T z-a) * (half H).f) x‖ ≤ _
    rw [((ht.hasFDerivAt.sub_const a).mul hs.hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos h₀]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) le_rfl
  refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans ?_
  rw [weighted_square,← half_square,energy,← sq_abs (T x-a)]
  nlinarith only [sq_nonneg (|T x-a| * (half H x * (1/2)) - half H x * ‖fderiv ℝ T.f x‖)]

end GaussianTilts.Paper.Prox
