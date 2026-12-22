module

public import GaussianTilts.LocalTestMean

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The fixed-sign conditional one-sided tails and the independent-column
tail used before imposing radial or stopping restrictions. -/

variable {m d i : ℕ} {β : Type*} {δ ξ h : ℝ} {l l₀ : Space d → β → ℝ}
  {p : Pair d}

def arcMean (l₀ : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  meanSlope l₀ δ (halfWidth d i) (rows i) (center p i j) (velocity p i j) v

def arcTest (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β)
    (ε : Signs (rows i)) (G : MatrixSample d (rows i)) :=
  statistic l δ (halfWidth d i) (center p i j) v ε (fresh (angle d i j) p ε G)

theorem amp_le (hd : 0 < d) (hi : i ≤ lastLevel d) : amp i ≤ 2*radius d := by
  unfold amp radius
  linarith [levels_le hd hi]

theorem bias_pos (i : ℕ) : 0 < bias i := div_pos (mul_pos Real.pi_pos (amp_pos _)) (by norm_num)
theorem bias_le (i : ℕ) : bias i ≤ 0.1*amp i := by
  unfold bias
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (amp_pos i).le, amp_pos i]
theorem bias_ge (i : ℕ) : 0.098*amp i ≤ bias i := by
  unfold bias
  linarith [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (amp_pos i).le, amp_pos i]

theorem tol_ratio (hd : 0 < d) (hδ : 0 < δ) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) :
    ξ / (δ * halfWidth d i) ≤ 1 / (100*(1+radius d)) := by
  have hh := halfWidth_pos hd i
  have hR := radius_ge hd
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul]
  exact tol_step hd hδ hξ hi

theorem tol_ratio_small (hd : 0 < d) (hδ : 0 < δ) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) :
    ξ / (δ * halfWidth d i) ≤ 0.001 := by
  have hR := radius_ge hd
  refine (tol_ratio hd hδ hξ hi).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem tol_bias (hd : 0 < d) (hδ : 0 < δ) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) :
    2*bias i*(ξ/(δ * halfWidth d i)) ≤ 0.004 := by
  have hR := radius_ge hd
  have hb := bias_pos i
  refine (mul_le_mul_of_nonneg_left (tol_ratio hd hδ hξ hi) (by positivity : 0 ≤ 2*bias i)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith [bias_le i, amp_le hd hi]

theorem mean_error_bound (hd : 0 < d) (i : ℕ) :
    radius d * halfWidth d i ^2 / 6 ≤ 0.001 := by
  have hr : 0 < radius d := by linarith [radius_ge hd]
  have hh := halfWidth_pos hd i
  have h₁ := (mul_le_mul_of_nonneg_right (halfWidth_le d i) hr.le).trans (halfWidth_radius hd)
  have h₂ := (halfWidth_le d i).trans (halfWidth_small hd)
  linarith [mul_le_mul h₁ h₂ hh.le (by norm_num)]

theorem mean_error_bias (hd : 0 < d) (hi : i ≤ lastLevel d) :
    bias i * (radius d * halfWidth d i ^2 / 6) ≤ 0.001 := by
  have hr : 0 < radius d := by linarith [radius_ge hd]
  have hh := halfWidth_pos hd i
  have h₁ := (mul_le_mul_of_nonneg_right (halfWidth_le d i) hr.le).trans (halfWidth_radius hd)
  have h₂ : bias i ≤ 0.2*radius d := by linarith [amp_le hd hi, bias_le i]
  refine (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ radius d * halfWidth d i ^2 / 6)).trans ?_
  linarith [pow_le_pow_left₀ (by positivity) h₁ 2]

variable [MeasurableSpace β] {ν : Measure β}
namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem slope_perturb (hh : 0 < h) (σ : ℝ) (U w : Space d) (v : β) :
    |slope l₀ δ σ h (U-h•w) (U+h•w) v -
      slope l₀ δ σ h (U-Real.sin h • w) (U+Real.sin h • w) v| ≤ ‖w‖*h^2/6 := by
  have hd := H.δpos
  have ha := H.smooth_lip σ (U + h • w) (U + Real.sin h • w) v
  have hb := H.smooth_lip σ (U - h • w) (U - Real.sin h • w) v
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hh.le))] at ha
  rw [dist_sub_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hh.le))] at hb
  have hi := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hh.le) (by positivity : 0 ≤ δ*‖w‖)
  rw [slope, slope, ← sub_div, abs_div, abs_of_pos (show 0 < 2*δ*h by positivity),
    div_le_iff₀ (by positivity)]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem arc_mean_error (hd : 0 < d) (hp : inside p) (i j : ℕ) (v : β) :
    |arcMean l₀ δ p i j v - arcSlope l₀ δ p i j v| ≤ radius d * halfWidth d i ^2 / 6 := by
  rw [arcMean, meanSlope, width_rows, arcSlope, node_right, node_left]
  refine (H.slope_perturb (halfWidth_pos hd i) _ _ _ _).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (speed_bound hp _) (sq_nonneg _)) (by norm_num)

theorem arc_test_subgaussian (hd : 0 < d) (p : Pair d) (i j : ℕ) (v : β) (ε : Signs (rows i)) :
    HasSubgaussianMGF (fun G => arcTest l₀ δ p i j v ε G - arcMean l₀ δ p i j v) 1
      (columnLaw d (rows i)) := by
  have h := gaussian_subgaussian_hilbert (H.test_lip (halfWidth_pos hd i) (center p i j)
    (velocity p i j) v ε (rows_pos i))
  rw [H.statistic_mean (halfWidth_pos hd i) (rows_ge i)] at h
  exact h

theorem arc_test_error (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) (ε : Signs (rows i)) (G : MatrixSample d (rows i)) :
    |(arcTest l δ p i j v ε G - arcSlope l₀ δ p i j v) -
      (arcTest l₀ δ p i j v ε G - arcMean l₀ δ p i j v)| ≤ 0.01 := by
  have he : |arcTest l δ p i j v ε G - arcTest l₀ δ p i j v ε G| ≤ 0.001 :=
    (H.statistic_error (halfWidth_pos hd i) _ _ _ _ (rows_pos i)).trans
      (tol_ratio_small hd H.δpos hξ hi)
  have hμ := (H.arc_mean_error hd hp i j v).trans (mean_error_bound hd i)
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  obtain ⟨hμ₁,hμ₂⟩ := abs_le.mp hμ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem arc_upper_tail (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p) (hi : i ≤ lastLevel d)
    (j : ℕ) (v : β) (ε : Signs (rows i)) {s : ℝ} (hs : 0 ≤ s) :
    (columnLaw d (rows i)).real {G | s + 0.01 ≤
      arcTest l δ p i j v ε G - arcSlope l₀ δ p i j v} ≤ Real.exp (-s^2/2) := by
  have ht := (H.arc_test_subgaussian hd p i j v ε).measure_ge_le hs
  rw [NNReal.coe_one, mul_one] at ht
  refine (measureReal_mono ?_).trans ht
  intro G h
  simp only [Set.mem_ofPred_eq] at h ⊢
  linarith [(abs_le.mp (H.arc_test_error hd hξ hp hi j v ε G)).2]

theorem arc_lower_tail (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p) (hi : i ≤ lastLevel d)
    (j : ℕ) (v : β) (ε : Signs (rows i)) {s : ℝ} (hs : 0 ≤ s) :
    (columnLaw d (rows i)).real {G | s + 0.01 ≤
      arcSlope l₀ δ p i j v - arcTest l δ p i j v ε G} ≤ Real.exp (-s^2/2) := by
  have ht := (H.arc_test_subgaussian hd p i j v ε).neg.measure_ge_le hs
  rw [NNReal.coe_one, mul_one] at ht
  refine (measureReal_mono ?_).trans ht
  intro G h
  simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h ⊢
  linarith [(abs_le.mp (H.arc_test_error hd hξ hp hi j v ε G)).1]

theorem independent_subgaussian (hh : 0 < h) (U : Space d) (v : β)
    (ε : Signs m) (hm : 0 < m) :
    HasSubgaussianMGF (statistic l₀ δ h U v ε) 1 (columnLaw d m) := by
  have ht := gaussian_subgaussian_hilbert (H.statistic_lip hh U v ε hm)
  simpa only [odd_center (statistic_odd l₀ δ h U v ε), sub_zero] using ht

theorem independent_upper_tail (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d)
    (U : Space d) (v : β) (ε : Signs (rows i)) :
    (columnLaw d (rows i)).real {V | 0.78*amp i < statistic l δ (halfWidth d i) U v ε V} ≤
      Real.exp (-0.28*(amp i)^2) := by
  have ha := amp_ge i
  have hs : 0 ≤ (0.78*amp i - 0.01) := by linarith
  have ht := (H.independent_subgaussian (halfWidth_pos hd i) U v ε (rows_pos i)).measure_ge_le hs
  rw [NNReal.coe_one, mul_one] at ht
  refine le_trans (measureReal_mono ?_) (ht.trans (Real.exp_le_exp.mpr ?_))
  · intro V h
    simp only [Set.mem_ofPred_eq] at h ⊢
    have he := (H.statistic_error (halfWidth_pos hd i) U v ε V (rows_pos i)).trans
      (tol_ratio_small hd H.δpos hξ hi)
    linarith [(abs_le.mp he).2]
  · nlinarith

end Regular

end GaussianTilts.Local
