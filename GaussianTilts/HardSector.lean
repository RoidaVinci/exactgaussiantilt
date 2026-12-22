module

public import GaussianTilts.HardDomain

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- A quarter disk inside the window. The change of variables
s = (z-a)² takes the interior into the lower half disk. -/
def center : ℂ := 1/500000
def root : ℂ := (4-8*Complex.I)/1000000
def sector : Set ℂ :=
  {z | 0 < (z-center).re ∧ (z-center).im < 0 ∧ ‖z-center‖ < 4}
def quadrant : Set ℂ :=
  {z | 0 ≤ (z-center).re ∧ (z-center).im ≤ 0 ∧ ‖z-center‖ ≤ 4}
def sqMap (z : ℂ) := (z-center)^2

variable {z : ℂ}

theorem center_re : center.re = 1/500000 := by norm_num [center,Complex.div_re,Complex.normSq_apply]
theorem center_im : center.im = 0 := by norm_num [center,Complex.div_im,Complex.normSq_apply]

theorem root_re : root.re = 4/1000000 := by
  norm_num [root,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

theorem root_im : root.im = -8/1000000 := by
  norm_num [root,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

theorem root_sector : root ∈ sector := by
  have h : ‖root-center‖^2 < (4:ℝ)^2 := by
    norm_num [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      root_re,root_im,center_re,center_im]
  refine ⟨?_,?_,(sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).mp h⟩ <;>
    norm_num [Complex.sub_re,Complex.sub_im,root_re,root_im,center_re,center_im]

theorem sector_open : IsOpen sector :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => (z-center).re)).inter
    ((isOpen_lt (by fun_prop : Continuous fun z : ℂ => (z-center).im) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun z : ℂ => ‖z-center‖) continuous_const))

theorem sector_bdd : Bornology.IsBounded sector :=
  (isBounded_ball (x := center) (r := 4)).subset fun z hz => by
    rw [mem_ball,dist_eq_norm]
    exact hz.2.2

theorem sector_cl : closure sector ⊆ quadrant := by
  have hc : IsClosed quadrant :=
    (isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => (z-center).re)).inter
      ((isClosed_le (by fun_prop : Continuous fun z : ℂ => (z-center).im) continuous_const).inter
        (isClosed_le (by fun_prop : Continuous fun z : ℂ => ‖z-center‖) continuous_const))
  exact closure_minimal (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩) hc

theorem quadrant_window : quadrant ⊆ window := by
  rintro z ⟨hr,_,hb⟩
  rw [Complex.sub_re,center_re] at hr
  refine ⟨by linarith,?_⟩
  have h : ‖center‖ < 1 := by
    norm_num [center,norm_div]
  linarith [norm_le_norm_sub_add z center]

theorem root_window : root ∈ window := quadrant_window (sector_cl (subset_closure root_sector))

theorem square_im (z : ℂ) : (sqMap z).im = 2*(z-center).re*(z-center).im := by
  rw [sqMap,pow_two, Complex.mul_im]
  ring

theorem square_re (z : ℂ) :
    (sqMap z).re = (z-center).re^2 - (z-center).im^2 := by
  rw [sqMap,pow_two, Complex.mul_re]
  ring

theorem square_bounds (hz : z ∈ quadrant) : (sqMap z).im ≤ 0 ∧ ‖sqMap z‖ ≤ 16 := by
  rw [square_im,sqMap,norm_pow]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hz.1) hz.2.1,
    (pow_le_pow_left₀ (norm_nonneg _) hz.2.2 2).trans (by norm_num)⟩

theorem square_boundary (hz : z ∈ frontier sector) :
    (sqMap z).im = 0 ∨ ‖sqMap z‖ = 16 := by
  obtain ⟨hr,hi,hb⟩ := sector_cl (frontier_subset_closure hz)
  rcases hr.eq_or_lt with he|hr
  · left
    rw [square_im,← he]
    ring
  rcases hi.eq_or_lt with he|hi
  · left
    rw [square_im,he,mul_zero]
  rcases hb.eq_or_lt with he|hb
  · right
    rw [sqMap,norm_pow,he]
    norm_num
  · exact (hz.2 (sector_open.interior_eq.symm ▸ (show z ∈ sector from ⟨hr,hi,hb⟩))).elim

end GaussianTilts.Paper.Hard
