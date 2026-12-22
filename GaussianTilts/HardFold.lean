module

public import GaussianTilts.HardSector

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- The two radial edges and the circular arc of the quarter disk
are all sent to the real line by folding the lower half disk. -/
def fold (s : ℂ) := s + 256/s

variable {s z : ℂ}

theorem fold_re (s : ℂ) : (fold s).re = s.re + 256*s.re/Complex.normSq s := by
  simp [fold,Complex.div_re]

theorem fold_im (s : ℂ) : (fold s).im = s.im - 256*s.im/Complex.normSq s := by
  simp [fold,Complex.div_im,sub_eq_add_neg]

theorem fold_nonneg (hs : s.im ≤ 0) (hr : ‖s‖ ≤ 16) : 0 ≤ (fold s).im := by
  by_cases h : s = 0
  · simp [h,fold]
  have hp := Complex.normSq_pos.mpr h
  rw [fold_im,sub_nonneg,div_le_iff₀ hp,mul_comm (256:ℝ)]
  apply mul_le_mul_of_nonpos_left _ hs
  rw [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans (by norm_num)

theorem fold_edge_im (hz : z ∈ frontier sector) : (fold (sqMap z)).im = 0 := by
  rw [fold_im]
  rcases square_boundary hz with hs|hs
  · simp [hs]
  · rw [Complex.normSq_eq_norm_sq,hs]
    ring

theorem fold_edge_re (hz : z ∈ frontier sector) (hl : 35 ≤ (fold (sqMap z)).re)
    (hu : (fold (sqMap z)).re ≤ 39) :
    ∃ q ∈ Icc (5/2:ℝ) (7/2), z = (q:ℂ) := by
  have hc := sector_cl (frontier_subset_closure hz)
  have he : (sqMap z).im = 0 := by
    rcases square_boundary hz with hi|hi
    · exact hi
    · rw [fold_re,Complex.normSq_eq_norm_sq, hi] at hl
      have ht := Complex.re_le_norm (sqMap z)
      linarith
  have hs : (sqMap z).re ≤ 16 :=
    (Complex.re_le_norm _).trans (square_bounds hc).2
  rw [fold_re,Complex.normSq_apply,he,mul_zero,add_zero] at hl hu
  have hp : 0 < (sqMap z).re := by
    by_contra! h
    have ht := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 256 by norm_num) h)
      (mul_self_nonneg (sqMap z).re)
    linarith
  have eq : 256*(sqMap z).re/((sqMap z).re*(sqMap z).re) =
      256/(sqMap z).re := by field_simp
  rw [eq] at hl hu
  have h₁ : 25/4 ≤ (sqMap z).re := by
    have ht := (div_le_iff₀ hp).mp (show 256/(sqMap z).re ≤ 39-(sqMap z).re by linarith)
    nlinarith [sq_nonneg (sqMap z).re]
  have h₂ : (sqMap z).re ≤ 12 := by
    have ht := (le_div_iff₀ hp).mp (show 35-(sqMap z).re ≤ 256/(sqMap z).re by linarith)
    by_contra! h
    nlinarith
  have h₃ : 0 < (z-center).re := by
    rw [square_re] at hp
    exact lt_of_le_of_ne hc.1 fun h => by rw [← h] at hp; nlinarith
  rw [square_im] at he
  have h₄ := (mul_eq_zero.mp he).resolve_left (by positivity)
  rw [square_re,h₄,Complex.sub_re,center_re] at h₁ h₂
  rw [Complex.sub_re,center_re] at h₃
  rw [Complex.sub_im,center_im,sub_zero] at h₄
  refine ⟨z.re,⟨?_,?_⟩,?_⟩
  · nlinarith
  · nlinarith
  · exact Complex.ext (by simp) (by simp [h₄])

theorem fold_root_im : 4 < (fold (sqMap root)).im := by
  rw [fold_im,Complex.normSq_apply,square_re,square_im]
  norm_num [Complex.sub_re, Complex.sub_im, root_re, root_im, center_re, center_im]

end GaussianTilts.Paper.Hard
