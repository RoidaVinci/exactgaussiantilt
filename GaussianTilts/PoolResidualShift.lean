module

public import GaussianTilts.PoolResidualMoment
public import GaussianTilts.BalancedNormal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

theorem density (h : ℝ → ℝ≥0∞) (hm : Measurable h) :
    (∫⁻ t, h t ∂seedLaw) = ∫⁻ t, ENNReal.ofReal (Miss.pdf t) * h t := by
  rw [seedLaw,gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm,Miss.pdf_eq]
  rfl

theorem pdf_anti {x y : ℝ} (h : |x| ≤ |y|) : Miss.pdf y ≤ Miss.pdf x := by
  have he : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -y^2/2 ≤ -x^2/2)) (by positivity)

theorem reflect_point (hφ : ∀ x, 0 ≤ φ x)
    (ht : ∀ x y, |x| ≤ |y| → φ y ≤ φ x) (x y : ℝ) :
    ENNReal.ofReal (Miss.pdf x) * ENNReal.ofReal (φ y) +
      ENNReal.ofReal (Miss.pdf y) * ENNReal.ofReal (φ x) ≤
    ENNReal.ofReal (Miss.pdf x) * ENNReal.ofReal (φ x) +
      ENNReal.ofReal (Miss.pdf y) * ENNReal.ofReal (φ y) := by
  have hp := (Miss.pdf_pos x).le
  have hq := (Miss.pdf_pos y).le
  rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul hq,
    ← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul hq,
    ← ENNReal.ofReal_add (mul_nonneg hp (hφ _)) (mul_nonneg hq (hφ _)),
    ← ENNReal.ofReal_add (mul_nonneg hp (hφ _)) (mul_nonneg hq (hφ _))]
  apply ENNReal.ofReal_mono
  rcases le_total |x| |y| with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr (pdf_anti h)) (sub_nonneg.mpr (ht x y h))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (pdf_anti h)) (sub_nonneg.mpr (ht y x h))]

/-- Pair a point with its reflection around the midpoint of the two
centres. The density and the centred weight have the same ordering. -/
theorem reflect (hφ : ∀ x, 0 ≤ φ x) (hm : Measurable φ)
    (ht : ∀ x y, |x| ≤ |y| → φ y ≤ φ x) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (φ (a-x)) ∂seedLaw) ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂seedLaw := by
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal (φ (a-x))) :=
    (hm.comp (measurable_const.sub measurable_id')).ennreal_ofReal
  rw [density _ hg,density _ hm.ennreal_ofReal]
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  have h (u : ℝ → ℝ≥0∞) (hu : Measurable u) :
      2*(∫⁻ x, ENNReal.ofReal (Miss.pdf x) * u x) =
       ∫⁻ x, ENNReal.ofReal (Miss.pdf x)*u x + ENNReal.ofReal (Miss.pdf (a-x))*u (a-x) := by
    have he : Measurable (fun x => ENNReal.ofReal (Miss.pdf x)*u x) :=
      Miss.pdf_continuous.measurable.ennreal_ofReal.mul hu
    rw [lintegral_add_left he,two_mul]
    exact congrArg (_+·) ((volume.measurePreserving_sub_left a).lintegral_comp he).symm
  rw [h _ hg,h _ hm.ennreal_ofReal]
  refine lintegral_mono fun x => ?_
  rw [sub_sub_cancel]
  exact reflect_point hφ ht x (a-x)

theorem shifted {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (shape (rate*s) (a+x/√s)) ∂seedLaw) ≤ ENNReal.ofReal (bound s) := by
  let f := fun x => shape (rate*s) (x/√s)
  have hm : Measurable f := (shape_m _).comp (measurable_id'.div_const _)
  have ht (x y : ℝ) (h : |x| ≤ |y|) : f y ≤ f x := by
    have hl : |x/√s| ≤ |y/√s| := by
      rw [abs_div,abs_div]
      exact div_le_div_of_nonneg_right h (abs_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (log_le_log (cosh_pos _) (cosh_le_cosh.mpr hl))
      (neg_nonpos.mpr (mul_pos rate_pos hs).le))
  refine le_trans ?_ ((reflect (fun x => (shape_pos _ _).le) hm ht (-(a*√s))).trans
    (scalar_bound hs))
  refine le_of_eq (lintegral_congr fun x => ?_)
  have he : (-(a*√s)-x)/√s = -(a+x/√s) := by field_simp; ring
  simp only [shape,he,cosh_neg]

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
