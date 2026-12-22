module

public import GaussianTilts.MissJointFinite

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {L h : ℝ} {k : ℕ}

theorem mills_le (h : ℝ) : millsIntegral h ≤ 1 := by
  rw [← integral_exp_neg_Ioi_zero]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrableOn_exp_neg_Ioi 0)
    (Eventually.of_forall fun _ => Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))

theorem mills_sharp (hh : 0 < h) : √(2*π) * h * Real.exp (h^2/2) * tail h ≤ 1 := by
  rw [mul_right_comm _ (Real.exp _),mul_assoc (√(2*π)),mills_identity hh]
  calc
    _ = millsIntegral h * (Real.exp (-(h^2)/2) * Real.exp (h^2/2)) := by
      have hp : 0 < √(2*π) := by positivity
      field_simp
    _ ≤ 1 := by
      rw [← Real.exp_add,show -(h^2)/2+h^2/2 = 0 by ring, Real.exp_zero,mul_one]
      exact mills_le h

def height (k : ℕ) (L : ℝ) := L/2 + Real.log k / L

theorem height_lower (hL : 4 ≤ L) (hk : 1 ≤ k) : L/2 ≤ height k L :=
  le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (by linarith))

theorem height_pos (hL : 4 ≤ L) (hk : 1 ≤ k) : 0 < height k L :=
  lt_of_lt_of_le (by linarith) (height_lower hL hk)

theorem height_upper (hL : 4 ≤ L) (hk : 1 ≤ k) (hu : (k:ℝ) ≤ Real.exp (L^2/2)) :
    height k L ≤ L := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he := (Real.log_le_iff_le_exp hk').mpr hu
  have hh : Real.log k / L ≤ L/2 := by
    rw [div_le_iff₀ (by linarith : 0 < L)]
    linarith
  unfold height
  linarith

theorem height_log (hL : 4 ≤ L) (k : ℕ) :
    L * height k L - L^2/2 = Real.log k := by
  have hp : 0 < L := by linarith
  unfold height
  field_simp
  ring

theorem scaled_tail (hL : 4 ≤ L) (hk : 1 ≤ k) :
    (1+L) * Real.exp ((height k L)^2/2) * tail (height k L) ≤ 1 := by
  have hh := height_pos hL hk
  have hp : 5/2 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
  have hb : 1+L ≤ √(2*π)*height k L :=
    le_trans (by linarith [height_lower hL hk])
      (mul_le_mul_of_nonneg_right hp hh.le)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (Real.exp_pos _).le) (tail_pos _).le) (mills_sharp hh)

theorem height_small (hL : 4 ≤ L) (hk : 1 ≤ k) :
    tail (height k L) ≤ 1/(4*k:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he : (k:ℝ) ≤ Real.exp ((height k L)^2/2) := by
    rw [← Real.log_le_iff_le_exp hk']
    linarith [height_log hL k,sq_nonneg (L - height k L)]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) he hk'.le (by linarith))
    (tail_pos _).le) (scaled_tail hL hk)

theorem height_mass (hL : 4 ≤ L) (hk : 1 ≤ k) (hu : (k:ℝ) ≤ Real.exp (L^2/2)) :
    1 + 1/(5*k:ℝ) < capZ L (height k L) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : (1:ℝ)/2 ≤ Phi (L-height k L) := by
    have h₀ : Phi 0 = 1/2 := by linarith [tail_zero,tail_eq 0]
    rw [← h₀]
    exact measureReal_mono (Iic_subset_Iic.mpr (sub_nonneg.mpr (height_upper hL hk hu)))
  have hz : Real.exp (L^2/2 - L * height k L) = 1/k := by
    rw [show L^2/2 - L * height k L = -Real.log k by linarith [height_log hL k],
      Real.exp_neg,Real.exp_log hk',one_div]
  have hb : 1/(5*k:ℝ) + 1/(4*k:ℝ) < (1/k:ℝ)*(1/2) := by
    field_simp
    norm_num
  rw [capZ,capMass,hz]
  linarith [height_small hL hk,tail_eq (height k L),
    mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 1/k)]

theorem height_exp (hL : 4 ≤ L) (hk : 1 ≤ k) :
    Real.exp ((height k L)^2/2) =
      Real.exp (L^2/8) * √k * Real.exp ((Real.log k)^2/(2*L^2)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < L := by linarith
  have hs : Real.exp (Real.log k / 2) = √k := by
    rw [← Real.log_sqrt hk'.le,Real.exp_log (by positivity)]
  rw [← hs,← Real.exp_add,← Real.exp_add]
  congr 1
  unfold height
  field_simp
  ring

end GaussianTilts.Miss.Joint
