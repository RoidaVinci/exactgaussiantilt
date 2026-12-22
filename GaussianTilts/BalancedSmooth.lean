module

public import GaussianTilts.BalancedScales
public import GaussianTilts.BalancedHilbert
public import GaussianTilts.LocalArc

@[expose] public section

/-! Variance matching for the Brownian jitter and the unobserved potential. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

def smooth (f : E d → ℝ) (σ : ℝ) (u : E d) :=
  ∫ z, f (u + σ • z) ∂stdGaussian (E d)

theorem affine_lip (hf : LipschitzWith 1 f) (u : E d) (σ : ℝ) :
    LipschitzWith ‖σ‖₊ (fun z => f (u + σ • z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hf.dist_le_mul (u+σ • x) (u+σ • y)
  rw [NNReal.coe_one,one_mul,dist_add_left,dist_smul₀] at h
  exact h

theorem smooth_lip (hf : LipschitzWith 1 f) (σ : ℝ) :
    LipschitzWith 1 (smooth f σ) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one,one_mul,dist_eq_norm,smooth,smooth,
    ← integral_sub (lipschitz_integrable (affine_lip hf _ _))
      (lipschitz_integrable (affine_lip hf _ _))]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hs (z : E d) : ‖f (u + σ • z) - f (v + σ • z)‖ ≤ dist u v := by
    rw [← dist_eq_norm]
    simpa using hf.dist_le_mul (u+σ • z) (v+σ • z)
  simpa using (integral_mono_of_nonneg (μ := stdGaussian (E d))
    (f := fun z => ‖f (u + σ • z) - f (v + σ • z)‖)
    (Filter.Eventually.of_forall fun z => norm_nonneg _)
    (integrable_const (dist u v)) (Filter.Eventually.of_forall hs))

theorem smooth_close (hf : LipschitzWith 1 f) {σ : ℝ} (hs : 0 ≤ σ) (u : E d) :
    |smooth f σ u - f u| ≤ σ * √(d:ℝ) := by
  have hi := lipschitz_integrable (affine_lip hf u σ)
  have hj := (IsGaussian.integrable_id (μ := stdGaussian (E d))).norm.const_mul σ
  have h (z : E d) : ‖f (u + σ • z) - f u‖ ≤ σ * ‖z‖ := by
    rw [← dist_eq_norm]
    have ha := hf.dist_le_mul (u+σ • z) u
    rwa [NNReal.coe_one,one_mul,dist_eq_norm (u+σ • z),add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hs] at ha
  have ht := integral_mono_of_nonneg (μ := stdGaussian (E d))
    (f := fun z => ‖f (u + σ • z) - f u‖)
    (Filter.Eventually.of_forall fun z => norm_nonneg _) hj (Filter.Eventually.of_forall h)
  have hk := (norm_integral_le_integral_norm _).trans ht
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    Real.norm_eq_abs,integral_const_mul] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left (Local.norm_mean_le d) hs)

theorem sum_gaussian {a b : ℝ} (h : a^2+b^2=1) :
    MeasurePreserving (fun p : Pair d => a • p.1 + b • p.2)
      ((stdGaussian (E d)).prod (stdGaussian (E d))) (stdGaussian (E d)) := by
  let Q := fun p : Pair d => (a • p.1 + b • p.2,b • p.1 - a • p.2)
  have he : MeasurePreserving Q (Local.pairLaw d) (Local.pairLaw d) := by
    refine Local.orthogonal_involution ?_ ?_ ?_ ?_
    · intro x y
      ext1 <;> simp only [Q,Prod.fst_add,Prod.snd_add,smul_add] <;> abel
    · intro s x
      ext1 <;> simp [Q,smul_add,smul_sub,smul_smul,mul_comm s]
    · intro p
      simp only [Q,norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]
      linear_combination (‖p.1‖^2 + ‖p.2‖^2) * h
    · intro p
      ext1
      · simp only [Q]
        linear_combination (norm := module) h • p.1
      · simp only [Q]
        linear_combination (norm := module) h • p.2
  exact measurePreserving_fst.comp he

theorem smooth_add (hf : LipschitzWith 1 f) (u : E d) {a b r : ℝ}
    (hr : 0 < r) (h : a^2+b^2=r^2) :
    (∫ x, smooth f b (u + a • x) ∂stdGaussian (E d)) = smooth f r u := by
  have hs : (a/r)^2 + (b/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,h,div_self (by positivity)]
  have hp := sum_gaussian (d := d) hs
  have hu := affine_lip hf u r
  have hi := (hp.integrable_comp hu.continuous.aestronglyMeasurable).mpr
    (lipschitz_integrable hu)
  have he : (∫ x, f (u + r • x) ∂stdGaussian (E d)) =
      ∫ p : Pair d, f (u + r • ((a/r) • p.1 + (b/r) • p.2))
        ∂(stdGaussian (E d)).prod (stdGaussian (E d)) := by
    rw [← integral_map hp.measurable.aemeasurable hu.continuous.aestronglyMeasurable,hp.map_eq]
  simp only [Function.comp_def] at hi
  rw [smooth,he,integral_prod _ hi]
  simp only [smul_add,smul_smul,mul_div_cancel₀ _ hr.ne',
    ← add_assoc,smooth]

theorem sigma_pos (hd : 0 < d) (P : Parameters) (i : ℕ) : 0 < sigma P d i := by
  have hi : (4:ℝ) ≤ size P i := by exact_mod_cast size_ge P i
  exact mul_pos (sqrt_pos.mpr (by linarith)) (sin_pos hd i)

theorem smooth_step (hp : Basic P) (hd : 0 < d) (hf : LipschitzWith 1 f)
    (u b : E d) (i : ℕ) :
    (∫ z, smooth f (sigma P d (i+1)) (u + jitter P i b z) ∂stdGaussian (E d)) =
      smooth f (sigma P d i) (u+b) := by
  simp only [jitter,← add_assoc]
  apply smooth_add hf _ (sigma_pos hd _ _)
  rw [step,sq_sqrt (sub_nonneg.mpr (clock hp hd i).le),sub_add_cancel]

end GaussianTilts.Paper.Balanced.Arc
