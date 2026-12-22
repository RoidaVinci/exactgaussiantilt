module

public import GaussianTilts.HardFold
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- An explicit analytic barrier. This rational representation removes
the singularity at the corner s = 0. Away from zero the quotient is
1/(fold(s) - 37 + i). -/
def den (s : ℂ) := s^2 + 256 + (-37+Complex.I)*s
def fraction (s : ℂ) := s / den s
def test (r : ℂ) := r*Complex.I - 4*r^2
def barrier (z : ℂ) := test (fraction (sqMap z))

variable {s z : ℂ}

theorem den_eq (hs : s ≠ 0) : den s = (fold s - 37 + Complex.I)*s := by
  rw [den,fold]
  field_simp
  ring

theorem den_ne (hz : z ∈ quadrant) : den (sqMap z) ≠ 0 := by
  by_cases he : sqMap z = 0
  · norm_num [he,den]
  rw [den_eq he]
  refine mul_ne_zero ?_ he
  have h := fold_nonneg (square_bounds hz).1 (square_bounds hz).2
  intro hf
  have hi := congrArg Complex.im hf
  norm_num at hi
  linarith

theorem fraction_eq (hs : s ≠ 0) : fraction s = (fold s - 37 + Complex.I)⁻¹ := by
  rw [fraction,den_eq hs,div_mul_eq_div_div,div_right_comm,div_self hs,one_div]

theorem test_re {w : ℂ} (hw : w ≠ 0) :
    (test w⁻¹).re = ((w.im-4)*Complex.normSq w + 8*w.im^2) / (Complex.normSq w)^2 := by
  have h := Complex.normSq_pos.mpr hw
  rw [test,Complex.sub_re,Complex.mul_I_re,Complex.mul_re,pow_two,Complex.mul_re]
  norm_num [Complex.inv_im,Complex.inv_re]
  field_simp
  rw [Complex.normSq_apply]
  ring

theorem test_real {w : ℂ} (hw : w.im = 1) :
    (test w⁻¹).re ≤ 5 ∧ (0 < (test w⁻¹).re → -2 < w.re ∧ w.re < 2) := by
  have hn : w ≠ 0 := fun h => by simp [h] at hw
  have hp : 0 < Complex.normSq w ^ 2 := pow_pos (Complex.normSq_pos.mpr hn) _
  rw [test_re hn,hw,div_le_iff₀ hp,lt_div_iff₀ hp]
  have ht : 1 ≤ Complex.normSq w := by
    rw [Complex.normSq_apply,hw]
    nlinarith [sq_nonneg w.re]
  constructor
  · nlinarith
  · rw [Complex.normSq_apply,hw]
    intro h
    constructor <;> nlinarith

theorem barrier_root : 0 < (barrier root).re := by
  have h := fold_root_im
  have hs : sqMap root ≠ 0 := fun he => by norm_num [he,fold] at h
  have hw : 4 < (fold (sqMap root) - 37 + Complex.I).im := by
    norm_num
    linarith
  have hw' : fold (sqMap root) - 37 + Complex.I ≠ 0 := fun he => by norm_num [he] at hw
  have ht := Complex.normSq_pos.mpr hw'
  rw [barrier, fraction_eq hs,test_re hw']
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hw) ht) (by positivity))
    (by positivity)

theorem barrier_edge (hz : z ∈ frontier sector) :
    (barrier z).re ≤ 5 ∧ (0 < (barrier z).re → ∃ q ∈ Icc (5/2:ℝ) (7/2), z = (q:ℂ)) := by
  by_cases he : sqMap z = 0
  · norm_num [barrier,he,fraction,test]
  have h := test_real (w := fold (sqMap z) - 37 + Complex.I) (by
    norm_num [fold_edge_im hz])
  rw [barrier,fraction_eq he]
  refine ⟨h.1,fun hp => ?_⟩
  have ha := h.2 hp
  norm_num at ha
  exact fold_edge_re hz (by linarith) (by linarith)

theorem barrier_diff : DifferentiableOn ℂ barrier quadrant := by
  have hd : DifferentiableOn ℂ (fun z => den (sqMap z)) quadrant := by
    unfold den sqMap
    fun_prop
  have h : DifferentiableOn ℂ (fun z => fraction (sqMap z)) quadrant :=
    DifferentiableOn.div (c := sqMap) (by unfold sqMap; fun_prop) hd (fun _ h => den_ne h)
  unfold barrier test
  fun_prop

end GaussianTilts.Paper.Hard
