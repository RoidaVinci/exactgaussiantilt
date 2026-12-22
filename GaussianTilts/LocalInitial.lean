module

public import GaussianTilts.LocalSmooth

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Common smoothed log partition and the initial slope. -/

variable {d : ℕ} {β : Type*} [MeasurableSpace β] {ν : Measure β}
  [IsProbabilityMeasure ν] {l l₀ : Space d → β → ℝ} {δ ξ σ h R : ℝ}

def endpointLoss (d : ℕ) (δ ξ σ : ℝ) := δ*σ*Real.sqrt d + ξ
def arcBound (d : ℕ) (δ ξ σ h R : ℝ) := δ*(h*R + σ*Real.sqrt d) + ξ

def slope (l₀ : Space d → β → ℝ) (δ σ h : ℝ) (a b : Space d) (v : β) :=
  (smooth l₀ σ b v - smooth l₀ σ a v) / (2*δ*h)

def averageSlope (ν : Measure β) (l l₀ : Space d → β → ℝ) (δ σ h : ℝ)
    (a b u : Space d) := ∫ v, slope l₀ δ σ h a b v ∂ν.tilted (l u)

/- Binary refinement is a martingale for a single global smoothing scale. -/
omit [MeasurableSpace β] in
theorem child_slopes (l₀ : Space d → β → ℝ) (δ σ h : ℝ)
    (a b c : Space d) (v : β) :
    (slope l₀ δ σ (h/2) a b v + slope l₀ δ σ (h/2) b c v)/2 =
      slope l₀ δ σ h a c v := by
  unfold slope
  rw [← add_div, add_comm (_ - _), sub_add_sub_cancel, div_div]
  ring_nf

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H
omit [IsProbabilityMeasure ν] in
theorem slope_bound (hh : 0 < h) (σ : ℝ) {a b : Space d}
    (hAB : dist a b ≤ 2*h*R) (v : β) :
    |slope l₀ δ σ h a b v| ≤ R := by
  have hδ := H.δpos
  rw [slope, abs_div, abs_of_pos (by positivity : 0 < 2*δ*h),
    div_le_iff₀ (by positivity : 0 < 2*δ*h)]
  apply (H.smooth_lip _ _ _ _).trans
  rw [dist_comm b a]
  linarith [mul_le_mul_of_nonneg_left hAB hδ.le]

omit [IsProbabilityMeasure ν] in
theorem arc_close (hs : 0 ≤ σ) {u z : Space d} (hz : dist z u ≤ h*R) (v : β) :
    |smooth l₀ σ z v - l u v| ≤ arcBound d δ ξ σ h R := by
  refine (abs_sub_le _ (smooth l₀ σ u v) _).trans ?_
  refine (add_le_add (H.smooth_lip σ z u v) (H.smooth_error hs u v)).trans ?_
  unfold arcBound
  linarith [mul_le_mul_of_nonneg_left hz H.δpos.le]

/-- One interval, with its own latent distribution at u. The comparison on
the right is an increment of the same function on every interval. -/
theorem arc_lower (hs : 0 ≤ σ) (hh : 0 < h)
    {a b u : Space d} (ha : dist a u ≤ h*R) (hb : dist b u ≤ h*R) :
    energy ν (smooth l₀ σ b) - energy ν (smooth l₀ σ a) -
      (arcBound d δ ξ σ h R)^2/2 ≤ 2*δ*h * averageSlope ν l l₀ δ σ h a b u := by
  have hδ := H.δpos
  have hξ := H.ξnonneg
  have hB : 0 ≤ arcBound d δ ξ σ h R := by
    have : 0 ≤ h*R := dist_nonneg.trans ha
    unfold arcBound
    positivity
  have := isProbabilityMeasure_tilted (H.finite u)
  have hm (z : Space d) : Measurable (fun v => smooth l₀ σ z v - l u v) :=
    (H.smooth_meas_v _ _).sub (H.l_meas u)
  have hI (z : Space d) (hz : dist z u ≤ h*R) :
      Integrable (fun v => smooth l₀ σ z v - l u v) (ν.tilted (l u)) :=
    Integrable.of_bound (hm z).aestronglyMeasurable (arcBound d δ ξ σ h R)
      (Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using H.arc_close hs hz v)
  have h₁ := (tilt_log_moment (H.finite u) (H.smooth_finite hs a)
    (hm a) hB (H.arc_close hs ha)).1
  have h₂ := (tilt_log_moment (H.finite u) (H.smooth_finite hs b)
    (hm b) hB (H.arc_close hs hb)).2
  rw [averageSlope, ← integral_const_mul]
  have he : (fun v => 2*δ*h * slope l₀ δ σ h a b v) =
      (fun v => (smooth l₀ σ b v - l u v) - (smooth l₀ σ a v - l u v)) := by
    ext v
    rw [slope, mul_div_cancel₀ _ (by positivity : 2*δ*h ≠ 0), sub_sub_sub_cancel_right]
  rw [he, integral_sub (hI b hb) (hI a ha)]
  linarith

/-- When adding the J arc comparisons there are exactly two global endpoint
terms. The J different choices of latent law do not affect the cancellation. -/
theorem initial_sum (hs : 0 ≤ σ) (hh : 0 < h) (J : ℕ) (z u : ℕ → Space d)
    (ha : ∀ i < J, dist (z i) (u i) ≤ h*R)
    (hb : ∀ i < J, dist (z (i+1)) (u i) ≤ h*R) :
    energy ν (l (z J)) - energy ν (l (z 0)) - 2*endpointLoss d δ ξ σ -
      (J:ℝ)*(arcBound d δ ξ σ h R)^2/2 ≤
      2*δ*h * ∑ i ∈ Finset.range J, averageSlope ν l l₀ δ σ h (z i) (z (i+1)) (u i) := by
  let F := fun i => energy ν (smooth l₀ σ (z i))
  have hsum := Finset.sum_le_sum (s := Finset.range J) (fun i hi =>
    H.arc_lower hs hh (ha i (Finset.mem_range.mp hi)) (hb i (Finset.mem_range.mp hi)))
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub F, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have h₁ := (abs_le.mp (H.energy_smooth_error hs (z J))).1
  have h₂ := (abs_le.mp (H.energy_smooth_error hs (z 0))).2
  dsimp only [F] at hsum
  unfold endpointLoss
  linarith

theorem initial_average (hs : 0 ≤ σ) (hh : 0 < h) {J : ℕ} (hJ : 0 < J)
    (z u : ℕ → Space d) (ha : ∀ i < J, dist (z i) (u i) ≤ h*R)
    (hb : ∀ i < J, dist (z (i+1)) (u i) ≤ h*R)
    {t : ℝ} (ht : t = 2*h*(J : ℝ)) :
    (energy ν (l (z J)) - energy ν (l (z 0))) / δ -
      (2*σ*Real.sqrt d + 2*ξ/δ + t*(arcBound d δ ξ σ h R)^2/(4*h*δ)) ≤
    t * ((∑ i ∈ Finset.range J,
      averageSlope ν l l₀ δ σ h (z i) (z (i+1)) (u i)) / J) := by
  have hδ := H.δpos
  have hsum := H.initial_sum hs hh J z u ha hb
  have hc : (J:ℝ) ≠ 0 := by positivity
  rw [ht]
  have hfactor (a : ℝ) : 2*h*(J:ℝ)*(a/J) = 2*h*a := by field_simp
  have hloss (b : ℝ) : 2*h*(J:ℝ)*b/(4*h*δ) = ((J:ℝ)*b/2)/δ := by field_simp; ring
  rw [hfactor, hloss]
  unfold endpointLoss at hsum
  field_simp
  linarith

end Regular
end GaussianTilts.Local
