module

public import GaussianTilts.LocalColumns

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The conditional mean of the ideal statistic and second moments of each
response for a fixed arc, sign vector and latent point. -/

variable {d m : ℕ} {β : Type*} {δ ξ h : ℝ} {l l₀ : Space d → β → ℝ}

theorem scaled_lip_second {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : LipschitzWith 1 (fun x => f x/c)) :
    MemLp f 2 (stdGaussian E) ∧
    (∫ z, f z ^ 2 ∂stdGaussian E) ≤ (∫ z, f z ∂stdGaussian E)^2 + c^2 := by
  let g := fun x => f x/c
  let μ := stdGaussian E
  have hm : Measurable g := hf.continuous.measurable
  have hs := gaussian_subgaussian_hilbert hf
  have hi : MemLp (fun x => g x - ∫ z, g z ∂μ) 2 μ := by
    simpa using hs.memLp 2
  have hg : MemLp g 2 μ := by
    have hh := hi.add (memLp_const (∫ z, g z ∂μ))
    simpa only [Pi.add_def, sub_add_cancel] using hh
  have he : f = (fun z => c*g z) := by
    ext1 z
    exact (mul_div_cancel₀ (f z) hc.ne').symm
  have hi' : MemLp f 2 μ := he.symm ▸ hg.const_mul c
  refine ⟨hi', ?_⟩
  have hv : variance g μ ≤ 1 := by
    rw [variance_eq_integral hm.aemeasurable]
    exact subgaussian_second (hm.sub measurable_const) hs
  have hv' : variance f μ ≤ c^2 := by
    rw [he, variance_const_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) hv
  rw [variance_eq_sub hi'] at hv'
  exact (sub_le_iff_le_add'.mp hv')

def meanSlope (l₀ : Space d → β → ℝ) (δ h : ℝ) (m : ℕ) (U w : Space d) (v : β) :=
  slope l₀ δ (h * Real.sqrt (m-1:ℝ)) h (U-h•w) (U+h•w) v

def rowResponse (l₀ : Space d → β → ℝ) (δ h : ℝ) (m : ℕ) (U w : Space d) (v : β) (z : Space d) :=
  difference l₀ δ h U v (w + Real.sqrt (m-1:ℝ) • z)

theorem difference_scale (l : Space d → β → ℝ) (δ h : ℝ) (U : Space d) (v : β)
    (V : Space d) (s : Bool) {c : ℝ} (hc : c ≠ 0) :
    (sign s*c) * difference l δ (h*c) U v V = difference l δ h U v ((sign s*c) • V) := by
  have hs : (sign s*c) • V = sign s • c • V := by rw [smul_smul]
  have hp : c * difference l δ (h*c) U v V = difference l δ h U v (c • V) := by
    rw [difference, difference, smul_smul, ← mul_assoc (2*δ) h, ← div_div, mul_div_cancel₀ _ hc]
  rw [hs, mul_assoc, hp]
  cases s
  · rw [sign_false, neg_one_smul, difference_odd, neg_one_mul]
  · rw [sign_true, one_smul, one_mul]

theorem scaled_response (hm : 1 < m) (l : Space d → β → ℝ) (δ h : ℝ)
    (U w : Space d) (v : β) (ε : Signs m) (b : Fin m) (G : MatrixSample d m) :
    (sign (ε b)*Real.sqrt m) * response l δ h U v (reconstruct (mode ε) G w) b =
      rowResponse l δ h m U w v (mix (rowWeight ε b) G) := by
  have hp : 0 < Real.sqrt m := by positivity
  rw [response, difference_scale l δ h U v _ _ hp.ne', scaled_row hm]
  rfl

theorem rowResponse_mean (hm : 1 < m) (l : Space d → β → ℝ) (δ h : ℝ)
    (U w : Space d) (v : β) (ε : Signs m) (b : Fin m)
    (hI : Integrable (rowResponse l δ h m U w v) (gaussian d)) :
    (∫ G, rowResponse l δ h m U w v (mix (rowWeight ε b) G) ∂columnLaw d m) =
      ∫ z, rowResponse l δ h m U w v z ∂gaussian d := by
  have hp := rowWeight_law (d := d) hm ε b
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact hI.aestronglyMeasurable)]

variable [MeasurableSpace β] {ν : Measure β}
namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem rowResponse_lip (hh : 0 < h) (hm : 1 < m) (U w : Space d) (v : β) :
    LipschitzWith 1 (fun z => rowResponse l₀ δ h m U w v z / Real.sqrt (m-1:ℝ)) := by
  have hc := Real.sqrt_pos.mpr (show 0 < (m:ℝ)-1 from sub_pos.mpr (by exact_mod_cast hm))
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  have ht := (H.difference_lip hh U v).dist_le_mul
    (w + Real.sqrt (m-1:ℝ) • x) (w + Real.sqrt (m-1:ℝ) • y)
  rw [Real.dist_eq, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc] at ht
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_right_comm, mul_assoc]
  exact ht

theorem rowResponse_moment (hh : 0 < h) (hm : 1 < m) (U w : Space d) (v : β) :
    MemLp (rowResponse l₀ δ h m U w v) 2 (gaussian d) ∧
    (∫ z, rowResponse l₀ δ h m U w v z ^2 ∂gaussian d) ≤
      (∫ z, rowResponse l₀ δ h m U w v z ∂gaussian d)^2 + ((m:ℝ)-1) := by
  have hc : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hm)
  simpa only [Real.sq_sqrt hc.le] using
    scaled_lip_second (Real.sqrt_pos.mpr hc) (H.rowResponse_lip hh hm U w v)

theorem rowResponse_integral (h : ℝ) (m : ℕ) (U w : Space d) (v : β) :
    (∫ z, rowResponse l₀ δ h m U w v z ∂gaussian d) = meanSlope l₀ δ h m U w v := by
  let c := h * Real.sqrt (m-1:ℝ)
  have hp (z : Space d) : U + h • (w + Real.sqrt (m-1:ℝ) • z) = U+h•w + c • z := by
    rw [smul_add, smul_smul, ← add_assoc]
  have hn (z : Space d) : U - h • (w + Real.sqrt (m-1:ℝ) • z) = U-h•w + c • (-z) := by
    rw [smul_add, smul_smul, smul_neg, sub_add_eq_sub_sub, sub_eq_add_neg (U - _)]
  simp only [rowResponse, difference, hp, hn, meanSlope, slope, integral_div]
  have hI : Integrable (fun z => l₀ (U-h•w+c • (-z)) v) (gaussian d) :=
    (gaussian_neg.integrable_comp (H.integrable_smooth c (U-h•w) v).aestronglyMeasurable).mpr
      (H.integrable_smooth _ _ _)
  rw [integral_sub (H.integrable_smooth c (U+h•w) v) hI]
  have he := gaussian_symmetry (fun z => l₀ (U-h•w+c • z) v)
  rw [he]
  rfl

theorem response_memLp (hh : 0 < h) (hm : 1 < m)
    (U w : Space d) (v : β) (ε : Signs m) (b : Fin m) :
    MemLp (fun G => response l₀ δ h U v (reconstruct (mode ε) G w) b) 2 (columnLaw d m) := by
  have hq : sign (ε b)*Real.sqrt m ≠ 0 := mul_ne_zero
    (by cases (ε b) <;> norm_num) (by positivity)
  have hI := (H.rowResponse_moment hh hm U w v).1
  have hi := (hI.comp_measurePreserving (rowWeight_law hm ε b)).const_mul
    (sign (ε b)*Real.sqrt m)⁻¹
  simpa only [Function.comp_def, ← scaled_response hm, inv_mul_cancel_left₀ hq] using hi

theorem response_square (hh : 0 < h) (hm : 1 < m)
    (U w : Space d) (v : β) (ε : Signs m) (b : Fin m) :
    (∫ G, (response l₀ δ h U v (reconstruct (mode ε) G w) b)^2 ∂columnLaw d m) ≤
      1 + (meanSlope l₀ δ h m U w v)^2/m := by
  have hp := rowWeight_law (d := d) hm ε b
  obtain ⟨hI,hs⟩ := H.rowResponse_moment hh hm U w v
  rw [H.rowResponse_integral] at hs
  have he : (∫ z, rowResponse l₀ δ h m U w v z ^2 ∂gaussian d) =
      ∫ G, rowResponse l₀ δ h m U w v (mix (rowWeight ε b) G)^2 ∂columnLaw d m := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hI.integrable_sq.aestronglyMeasurable)]
  rw [he] at hs
  simp only [← scaled_response hm, mul_pow, sign_sq, Real.sq_sqrt (Nat.cast_nonneg m),
    one_mul, integral_const_mul] at hs
  have hmp : 0 < (m:ℝ) := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ hmp]
  linarith

theorem statistic_mean (hh : 0 < h) (hm : 1 < m)
    (U w : Space d) (v : β) (ε : Signs m) :
    (∫ G, statistic l₀ δ h U v ε (reconstruct (mode ε) G w) ∂columnLaw d m) =
      meanSlope l₀ δ h m U w v := by
  have hi := (H.rowResponse_moment hh hm U w v).1.integrable (by norm_num)
  have he (G : MatrixSample d m) (b : Fin m) :
      mode ε b * response l₀ δ h U v (reconstruct (mode ε) G w) b =
      (rowResponse l₀ δ h m U w v (mix (rowWeight ε b) G))/m := by
    have hmp : 0 < (m:ℝ) := by positivity
    rw [← scaled_response hm, mode, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hmp.ne',
      mul_right_comm (sign _) (Real.sqrt _), mul_assoc _ (Real.sqrt m), ← sq, Real.sq_sqrt hmp.le]
  simp only [statistic, he]
  rw [integral_finsetSum]
  · simp only [integral_div, rowResponse_mean hm _ _ _ _ _ _ _ _ hi, H.rowResponse_integral,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _
        (show (m:ℝ) ≠ 0 by positivity)]
  · exact fun b _ => ((rowWeight_law hm ε b).integrable_comp hi.aestronglyMeasurable
      |>.mpr hi).div_const _

end Regular
end GaussianTilts.Local
