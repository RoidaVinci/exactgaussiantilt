module

public import GaussianTilts.BalancedSmooth
public import GaussianTilts.BalancedMeans

@[expose] public section

/-! Geometry of the conditional slopes. Each column probes f once.
Its scale is the same for all positions of that level. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

def point (p : Pair d) (i j : ℕ) := position p (2*(j:ℝ)*width d i)

def potential (P : Parameters) (f : E d → ℝ) (p : Pair d) (i j : ℕ) (b : E d) :=
  smooth f (sigma P d i) (point p i j + b)

def rate (P : Parameters) (f : E d → ℝ) (p : Pair d) (i j : ℕ) (b : E d) :=
  (potential P f p i (j+1) b - potential P f p i j b) / (2 * width d i)

theorem left (p : Pair d) (i j : ℕ) (b : E d) :
    point p i j + b = center p i j b - sin (width d i) • tangent p i j := by
  have he : 2*(j:ℝ)*width d i = angle d i j - width d i := by unfold angle; ring
  rw [point,he,center,tangent]
  unfold position speed
  rw [sin_sub,cos_sub]
  module

theorem right (p : Pair d) (i j : ℕ) (b : E d) :
    point p i (j+1) + b = center p i j b + sin (width d i) • tangent p i j := by
  have he : 2*(↑(j+1:ℕ):ℝ)*width d i = angle d i j + width d i := by
    unfold angle
    push_cast
    ring
  rw [point,he,center,tangent]
  unfold position speed
  rw [sin_add,cos_add]
  module

theorem tangent_bound (p : Pair d) (i j : ℕ) : ‖tangent p i j‖ ≤ radius p := by
  apply Real.le_sqrt_of_sq_le
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (Local.rotate_sq (angle d i j) p).le

theorem rate_bound (hd : 0 < d) (hf : LipschitzWith 1 f) (P : Parameters)
    (p : Pair d) (i j : ℕ) (b : E d) : |rate P f p i j b| ≤ radius p := by
  have hw := width_pos hd i
  rw [rate,abs_div,abs_of_pos (by positivity : 0 < 2 * width d i),
    div_le_iff₀ (by positivity : 0 < 2 * width d i),potential,potential,right,left,
    ← Real.dist_eq]
  apply (smooth_lip hf _ |>.dist_le_mul _ _).trans
  have he (a v : E d) : (a+v) - (a-v) = (2:ℝ) • v := by module
  rw [NNReal.coe_one,one_mul,dist_eq_norm,he,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (sin_pos hd _)]
  have h := mul_le_mul (Real.sin_le hw.le) (tangent_bound p i j)
    (norm_nonneg _) hw.le
  linarith

theorem probe_lip (hd : 0 < d) (hf : LipschitzWith 1 f) (P : Parameters)
    (i : ℕ) (u : E d) : LipschitzWith 1 (probe P f i u) := by
  have hm := size_pos P i
  have hw := width_pos hd i
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [probe,probe,NNReal.coe_one,one_mul,Real.dist_eq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < width d i * √(size P i:ℝ)),div_le_iff₀ (by positivity)]
  have h := (affine_lip hf u (scale P d i)).dist_le_mul x y
  have hs : 0 ≤ scale P d i := mul_nonneg (sqrt_nonneg _) (sin_pos hd _).le
  rw [Real.dist_eq,coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg hs] at h
  apply h.trans
  rw [scale,mul_comm (√(size P i:ℝ)),mul_comm (dist _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sin_le hw.le)
    (sqrt_nonneg _)) dist_nonneg

theorem slot_formula (P : Parameters) (f : E d → ℝ) (u w : E d) (i : ℕ) (b : ℝ) :
    slotMean (halfCount P i) (probe P f i u) w b =
      smooth f (b * sigma P d i) (u + (b * sin (width d i)) • w) /
        (width d i * √(size P i:ℝ)) := by
  have h : 0 < √(size P i:ℝ) := by have := size_pos P i; positivity
  unfold slotMean probe smooth
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change f (u + scale P d i • ((b / √(size P i:ℝ)) •
    (w + √((size P i:ℝ)-1) • z))) / _ = _
  have he : scale P d i * (b / √(size P i:ℝ)) = b * sin (width d i) := by
    unfold scale
    field_simp
  rw [smul_smul,he,sigma]
  congr 2
  module

theorem smooth_neg (f : E d → ℝ) (σ : ℝ) (u : E d) :
    smooth f (-σ) u = smooth f σ u := by
  have h := Local.gaussian_symmetry (fun z : E d => f (u + σ • z))
  simpa only [smul_neg,neg_smul,smooth] using! h

theorem slope_eq_rate (P : Parameters) (f : E d → ℝ) (p : Pair d)
    (i j : ℕ) (b : E d) :
    slope (halfCount P i) (probe P f i (center p i j b)) (tangent p i j) =
      rate P f p i j b := by
  rw [slope,slot_formula,slot_formula,one_mul,one_mul,neg_one_mul,neg_one_mul,smooth_neg,
    neg_smul,← sub_eq_add_neg,rate,potential,potential,right,left]
  change √(size P i:ℝ) * _ / 2 = _
  have hs : 0 < √(size P i:ℝ) := by have := size_pos P i; positivity
  rw [← sub_div,mul_div_assoc',mul_comm (√(size P i:ℝ)),mul_div_mul_right _ _ hs.ne',
    div_div,mul_comm (width d i)]

end GaussianTilts.Paper.Balanced.Arc
