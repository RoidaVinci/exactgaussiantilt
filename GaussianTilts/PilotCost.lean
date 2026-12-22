module

public import GaussianTilts.PilotRefine

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Deterministic cost arithmetic for initialization, search, refinement and
confidence amplification. The one label experiment costs n times (1 + D),
where D is the Lʳ bound for one unit sampler invocation. -/
open Transport

def experimentCost (D : ℝ) (n : ℕ) := (1 + D) * (n:ℝ)
def searchCost (D L : ℝ) (n : ℕ) :=
  1 + ∑ i ∈ Finset.range n, experimentCost D (searchSteps L (width L i))
def oneRunCost (D L τ : ℝ) :=
  searchCost D L (depth L) + sampleCount τ * experimentCost D (refineSteps L τ)
def fullCost (D L τ α : ℝ) := boostCount α * oneRunCost D L τ

def refineConstant := 4 * (1 + gapConstant threshold) * (2 * Real.log (2*windowRatio) + 1)
def sampleConstant := 72 * (4*windowRatio)^2
def runConstant (D : ℝ) :=
  (1+D) * (80002 + sampleConstant * refineConstant)
def pilotConstant (D : ℝ) := 64 * runConstant D * scale 1

def pilotScale (B τ α : ℝ) := scale B * τ⁻¹^2 * Real.log (2/τ) * Real.log (1/α)
def publicL (B : ℝ) := max 1 (Real.sqrt B)

variable {D B L τ α : ℝ}

theorem half_le_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

theorem half_le_log_tol (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    (1:ℝ)/2 ≤ Real.log (2/τ) :=
  half_le_log_two.trans (Real.log_le_log (by norm_num)
    (le_div_iff₀ hτ |>.mpr (by linarith)))

theorem half_le_log_conf (hα : 0 < α) (hα' : α ≤ 1/4) :
    (1:ℝ)/2 ≤ Real.log (1/α) :=
  half_le_log_two.trans (Real.log_le_log (by norm_num)
    (le_div_iff₀ hα |>.mpr (by linarith)))

theorem label_log_const : 0 ≤ Real.log (2*windowRatio) :=
  Real.log_nonneg (by linarith [windowRatio_ge])

theorem refineConstant_pos : 0 < refineConstant := by
  have := gapConstant_positive threshold
  have := label_log_const
  unfold refineConstant
  positivity

theorem sampleConstant_pos : 0 < sampleConstant := by
  have := windowRatio_pos
  unfold sampleConstant
  positivity

theorem runConstant_pos (hD : 0 ≤ D) : 0 < runConstant D := by
  have := refineConstant_pos
  have := sampleConstant_pos
  unfold runConstant
  positivity

theorem pilotConstant_pos (hD : 0 ≤ D) : 0 < pilotConstant D :=
  mul_pos (mul_pos (by norm_num) (runConstant_pos hD)) (scale_pos _)

theorem ceil_le_twice {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2*x :=
  (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)

theorem refineSteps_le (L : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    (refineSteps L τ : ℝ) ≤ refineConstant * scale (L^2) * Real.log (2/τ) := by
  have ht := half_le_log_tol hτ hτ'
  have hw := windowRatio_pos
  have hlog : Real.log (1/labelTol τ) = Real.log (2*windowRatio) + Real.log (2/τ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    unfold labelTol
    congr 1
    field_simp
    norm_num
  have hg := gapConstant_positive threshold
  have hm : 1 ≤ mixTime L threshold :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hg.le) (scale_one_le _)
  have h : 1 ≤ 2 * mixTime L threshold * Real.log (1/labelTol τ) := by
    have hl : 1/2 ≤ Real.log (1/labelTol τ) := by linarith [label_log_const]
    nlinarith
  refine (ceil_le_twice h).trans ?_
  have hl : Real.log (1/labelTol τ) ≤
      (2 * Real.log (2*windowRatio) + 1) * Real.log (2/τ) := by
    nlinarith [mul_le_mul_of_nonneg_left ht label_log_const]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (mul_pos (by norm_num) (mixTime_pos _ _)).le) (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  unfold refineConstant mixTime
  ring

theorem sampleCount_le (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    (sampleCount τ : ℝ) ≤ sampleConstant * τ⁻¹^2 := by
  have ht := labelTol_pos hτ
  have hr := windowRatio_pos
  have h : 1 ≤ 36 / (labelTol τ)^2 := by
    rw [one_le_div (by positivity)]
    nlinarith [labelTol_small hτ hτ']
  refine (ceil_le_twice h).trans_eq ?_
  unfold labelTol sampleConstant
  field_simp
  ring

theorem boostCount_le (hα : 0 < α) (hα' : α ≤ 1/4) :
    (boostCount α : ℝ) ≤ 64 * Real.log (1/α) := by
  refine (ceil_le_twice (show 1 ≤ 32 * Real.log (1/α) by
    linarith [half_le_log_conf hα hα'])).trans_eq ?_
  ring

theorem searchCost_le (hD : 0 ≤ D) (hL : 1 ≤ L) :
    searchCost D L (depth L) ≤ (1+D) * 40001 * scale (L^2) := by
  unfold searchCost experimentCost
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (search_cost_total hL)
    (show 0 ≤ 1+D by positivity)
  have h' : 1 ≤ (1+D)*scale (L^2) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (scale_one_le _)
  linarith

theorem runCost_le (hD : 0 ≤ D) (hL : 1 ≤ L) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    oneRunCost D L τ ≤
      runConstant D * scale (L^2) * τ⁻¹^2 * Real.log (2/τ) := by
  have h₁ : (1:ℝ) ≤ τ⁻¹^2 :=
    one_le_pow₀ (one_le_inv₀ hτ |>.mpr hτ')
  have h₂ := half_le_log_tol hτ hτ'
  have h₃ : (1:ℝ) ≤ 2 * τ⁻¹^2 * Real.log (2/τ) := by nlinarith
  have h₄ := scale_pos (L^2)
  have h₅ := sampleConstant_pos
  have h₆ := (searchCost_le hD hL).trans (le_mul_of_one_le_right (by positivity) h₃)
  have h₇ := mul_le_mul (sampleCount_le hτ hτ')
    (mul_le_mul_of_nonneg_left (refineSteps_le L hτ hτ') (show 0 ≤ 1+D by positivity))
    (by positivity) (by positivity)
  refine (add_le_add h₆ h₇).trans_eq ?_
  unfold runConstant
  ring

theorem publicL_ge (B : ℝ) : 1 ≤ publicL B := le_max_left _ _

theorem publicScale_le (hB : 0 ≤ B) : scale ((publicL B)^2) ≤ scale 1 * scale B := by
  unfold publicL
  rcases le_total 1 (Real.sqrt B) with h|h
  · rw [max_eq_right h, Real.sq_sqrt hB]
    exact le_mul_of_one_le_left (scale_pos _).le (by simpa using scale_one_le 1)
  · rw [max_eq_left h, one_pow]
    exact le_mul_of_one_le_right (scale_pos _).le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        (Real.one_le_exp (by positivity)))

theorem fullCost_le (hD : 0 ≤ D) (hB : 0 ≤ B) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    fullCost D (publicL B) τ α ≤ pilotConstant D * pilotScale B τ α := by
  have h₁ : 0 ≤ Real.log (2/τ) := by linarith [half_le_log_tol hτ hτ']
  have h₂ : 0 ≤ Real.log (1/α) := by linarith [half_le_log_conf hα hα']
  have h₃ := (runConstant_pos hD).le
  have h₄ := (runCost_le hD (publicL_ge B) hτ hτ').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (publicScale_le hB) h₃) (sq_nonneg _)) h₁)
  refine (mul_le_mul (boostCount_le hα hα') h₄ ?_ (by positivity)).trans_eq ?_
  · unfold oneRunCost searchCost experimentCost
    positivity
  · unfold pilotConstant pilotScale
    ring

end GaussianTilts.Pilot
