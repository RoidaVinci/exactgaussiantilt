module

public import GaussianTilts.PilotSchedule

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Refinement by independent tilted labels, clipping and the inverse
logistic link. The definitions are numerical functions of public parameters. -/
open Transport

def windowRatio := 1 + Real.exp threshold
def clip (x : ℝ) := max (1/windowRatio) (min (1-1/windowRatio) x)
def reconstruct (a x : ℝ) := a + (Real.log (clip x) - Real.log (1-clip x))
def labelTol (τ : ℝ) := τ / (4 * windowRatio)
def refineSteps (L τ : ℝ) :=
  ⌈2 * mixTime L threshold * Real.log (1 / labelTol τ)⌉₊
def sampleCount (τ : ℝ) := ⌈36 / (labelTol τ)^2⌉₊
def boostCount (α : ℝ) := ⌈32 * Real.log (1/α)⌉₊

theorem windowRatio_ge : 2 ≤ windowRatio := by
  unfold windowRatio
  linarith [Real.one_le_exp threshold_pos.le]

theorem windowRatio_pos : 0 < windowRatio := by linarith [windowRatio_ge]

theorem clip_lower (x : ℝ) : 1/windowRatio ≤ clip x := le_max_left _ _
theorem clip_upper (x : ℝ) : 1/windowRatio ≤ 1 - clip x := by
  have he : 1/windowRatio ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) windowRatio_ge
  have h : clip x ≤ 1-1/windowRatio := max_le (by linarith) (min_le_left _ _)
  linarith

@[fun_prop] theorem clip_continuous : Continuous clip := by
  unfold clip
  fun_prop

@[fun_prop] theorem reconstruct_meas :
    Measurable (fun p : ℝ × ℝ => reconstruct p.1 p.2) := by
  unfold reconstruct
  fun_prop

variable {b x y τ α L : ℝ}

theorem clip_contraction (hb : |b| ≤ threshold) (x : ℝ) :
    |clip x - fraction b| ≤ |x - fraction b| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hl := fraction_mono h₁
  rw [fraction_neg, fraction_compl] at hl
  have hu : fraction b ≤ 1 - 1/windowRatio := by
    have h := fraction_compl threshold
    exact (fraction_mono h₂).trans (by unfold windowRatio; linarith)
  change 1/windowRatio ≤ fraction b at hl
  unfold clip
  rw [abs_le]
  have h := abs_nonneg (x - fraction b)
  constructor
  · rw [le_sub_iff_add_le]
    refine le_trans ?_ (le_max_right _ _)
    exact le_min (by linarith) (by linarith [(abs_le.mp (le_refl |x - fraction b|)).1])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) ((min_le_right _ _).trans
      (by linarith [le_abs_self (x - fraction b)]))

theorem log_diff_one (hx : 1/windowRatio ≤ x) (hy : 1/windowRatio ≤ y) :
    Real.log x - Real.log y ≤ windowRatio * |x-y| := by
  have hw := windowRatio_pos
  have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hyp : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [← Real.log_div hxp.ne' hyp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hxp hyp)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hyp]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mp hy) (abs_nonneg (x-y))
  linarith [le_abs_self (x-y)]

theorem log_diff (hx : 1/windowRatio ≤ x) (hy : 1/windowRatio ≤ y) :
    |Real.log x - Real.log y| ≤ windowRatio * |x-y| := by
  have h := log_diff_one hy hx
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith, log_diff_one hx hy⟩

theorem logit_fraction (b : ℝ) : Real.log (fraction b) - Real.log (1-fraction b) = b := by
  rw [fraction_compl, fraction, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_one]
  ring

theorem reconstruct_le (hb : |b| ≤ threshold) (a x : ℝ) :
    |reconstruct a x - (a+b)| ≤ 2 * windowRatio * |x - fraction b| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hl := fraction_mono h₁
  rw [fraction_neg, fraction_compl] at hl
  have hu : 1/windowRatio ≤ 1 - fraction b := by
    unfold windowRatio
    linarith [fraction_compl threshold, fraction_mono h₂]
  have h := log_diff (clip_lower x) hl
  have h' := log_diff (clip_upper x) hu
  rw [show 1 - clip x - (1 - fraction b) = -(clip x - fraction b) from by ring, abs_neg] at h'
  have hc := mul_le_mul_of_nonneg_left (clip_contraction hb x) windowRatio_pos.le
  unfold reconstruct
  apply abs_le.mpr
  constructor <;> linarith [logit_fraction b, (abs_le.mp h).1, (abs_le.mp h).2,
    (abs_le.mp h').1, (abs_le.mp h').2]

theorem labelTol_pos (hτ : 0 < τ) : 0 < labelTol τ :=
  div_pos hτ (mul_pos (by norm_num) windowRatio_pos)

theorem labelTol_small (_hτ : 0 < τ) (hτ' : τ ≤ 1) : labelTol τ ≤ 1/2 := by
  rw [labelTol, div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) windowRatio_pos)]
  linarith [windowRatio_ge]

theorem refineSteps_pos (L : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1) : 0 < refineSteps L τ := by
  have h : 0 < Real.log (1/labelTol τ) := Real.log_pos ((one_lt_div (labelTol_pos hτ)).mpr
    (by linarith [labelTol_small hτ hτ']))
  have := mixTime_pos L threshold
  exact Nat.ceil_pos.mpr (by positivity)

theorem sampleCount_pos (hτ : 0 < τ) : 0 < sampleCount τ := by
  have := labelTol_pos hτ
  exact Nat.ceil_pos.mpr (by positivity)

theorem boostCount_pos (hα : 0 < α) (hα' : α ≤ 1/4) : 0 < boostCount α := by
  have : 0 < Real.log (1/α) := Real.log_pos ((one_lt_div hα).mpr (by linarith))
  exact Nat.ceil_pos.mpr (by positivity)

theorem reconstruct_good {d : ℕ} {f : Space d → ℝ} {ξ a : ℝ}
    (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hτ : 0 < τ) (ha : |logZ f - a| ≤ threshold)
    (hx : |x - labelProbability f L a (refineSteps L τ)| ≤ labelTol τ) :
    |reconstruct a x - logZ f| ≤ τ := by
  have h := label_refined hL hξ hf threshold_pos.le (abs_le.mp ha).2 (labelTol_pos hτ)
    (n := refineSteps L τ) (Nat.le_ceil _)
  have he := (abs_sub_le x _ _).trans (add_le_add hx h)
  have hr := reconstruct_le ha a x
  rw [add_sub_cancel] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_left he (mul_pos (by norm_num) windowRatio_pos).le).trans_eq ?_)
  unfold labelTol
  have := windowRatio_pos
  field_simp
  ring

end GaussianTilts.Pilot
