module

public import GaussianTilts.PilotBracket

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Far-offset one-step bounds and search updates. We exhibit the exponential
error first and use a reciprocal majorant for summation over the search. -/
open Transport

def searchConstant := 4 + 10000 * √(2*traceConstant)
def threshold := 400 * searchConstant
def searchSteps (L w : ℝ) := ⌈scale (L^2) * Real.exp (-w/5000)⌉₊
def retained (w a : ℝ) (outcome : Bool) := if outcome then a + w/8 else a - w/8

variable {L w b a : ℝ}

theorem searchConstant_ge : 4 ≤ searchConstant :=
  le_add_of_nonneg_right (by positivity)

theorem threshold_ge : 1 ≤ threshold := by
  unfold threshold
  linarith [searchConstant_ge]

theorem threshold_pos : 0 < threshold := lt_of_lt_of_le zero_lt_one threshold_ge

theorem searchSteps_pos (L w : ℝ) : 0 < searchSteps L w :=
  Nat.ceil_pos.mpr (mul_pos (scale_pos _) (Real.exp_pos _))

theorem exp_neg_recip {A : ℝ} (hA : 0 < A) (hw : 0 < w) :
    Real.exp (-w/A) ≤ A/w := by
  rw [neg_div, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hw]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w/A)) hA.le
  rw [mul_add, mul_div_cancel₀ _ hA.ne'] at h
  linarith

theorem searchSteps_cost (hL : 1 ≤ L) (hw : 0 < w) (hwL : w ≤ 17*L^2) :
    (searchSteps L w : ℝ) ≤ 10000 * scale (L^2) / w := by
  have h : 1 ≤ scale (L^2) * Real.exp (-w/5000) := by
    rw [scale_sq (by linarith), mul_assoc, ← Real.exp_add]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by nlinarith))
  refine (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans ?_
  have he := mul_le_mul_of_nonneg_left (exp_neg_recip (by norm_num : (0:ℝ)<5000) hw)
    (scale_pos (L^2)).le
  calc
    _ ≤ 2 * (scale (L^2) * (5000 / w)) := by linarith
    _ = _ := by ring

theorem trace_scaled (hL : 1 ≤ L) (b : ℝ) :
    traceBound L b * L^2 ≤ scale (L^2) *
      (traceConstant * (Real.exp (-b/4) + Real.exp (-L^2/128))) := by
  have := traceConstant_positive
  rw [traceBound]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (gapScale_le hL) (by positivity))
  unfold gapScale
  ring

theorem accelerated_trace (hL : 1 ≤ L) (hw : 0 < w) (hwL : w ≤ 17*L^2)
    (hb : w/4 ≤ b) :
    traceBound L b * L^2 / searchSteps L w ≤
      (√(2*traceConstant) * Real.exp (-w/10000))^2 := by
  have := traceConstant_positive
  rw [div_le_iff₀ (by exact_mod_cast searchSteps_pos L w)]
  refine (trace_scaled hL b).trans ((le_trans ?_
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _))))
  have h1 := Real.exp_le_exp.mpr (show -b/4 ≤ -w/5000 + 2*(-w/10000) by linarith)
  have h2 := Real.exp_le_exp.mpr (show -L^2/128 ≤ -w/5000 + 2*(-w/10000) by linarith)
  rw [Real.exp_add, two_mul, Real.exp_add] at h1 h2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    this.le) (scale_pos _).le).trans_eq ?_
  ring

variable {d : ℕ} {ξ : ℝ} {f : Space d → ℝ}

theorem search_low (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hw : 0 < w)
    (ha : logZ f-a ≤ -w/4) :
    labelProbability f L a (searchSteps L w) ≤ searchConstant / w := by
  refine (label_upper hL hf a _).trans ((fraction_le_exp _).trans ?_)
  refine (Real.exp_le_exp.mpr ha).trans ?_
  exact (exp_neg_recip (by norm_num) hw).trans (div_le_div_of_nonneg_right searchConstant_ge hw.le)

theorem search_high (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hw : 0 < w) (hwL : w ≤ 17*L^2) (ha : w/4 ≤ logZ f-a) :
    1 - labelProbability f L a (searchSteps L w) ≤
      Real.exp (-w/4) + √(2*traceConstant) * Real.exp (-w/10000) := by
  have h1 : 1 - fraction (logZ f-a) ≤ Real.exp (-w/4) := by
    rw [← fraction_neg]
    exact (fraction_le_exp _).trans (Real.exp_le_exp.mpr (by linarith))
  have h2 := (label_test hL hξ hf (by linarith : 0 ≤ logZ f-a) (searchSteps_pos L w)).2
  have h3 := h2.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (fraction_lt_one _).le)
  have h4 := Real.sqrt_le_sqrt (accelerated_trace hL hw hwL ha)
  rw [Real.sqrt_sq (by positivity)] at h4
  linarith

theorem search_high_bound (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hw : 0 < w) (hwL : w ≤ 17*L^2) (ha : w/4 ≤ logZ f-a) :
    1 - labelProbability f L a (searchSteps L w) ≤ searchConstant / w := by
  refine (search_high hL hξ hf hw hwL ha).trans ?_
  refine (add_le_add (exp_neg_recip (by norm_num : (0:ℝ)<4) hw)
    (mul_le_mul_of_nonneg_left (exp_neg_recip (by norm_num : (0:ℝ)<10000) hw)
      (Real.sqrt_nonneg _))).trans_eq ?_
  unfold searchConstant
  ring

theorem search_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hw : 0 < w) (hwL : w ≤ 17*L^2) (ha : |logZ f-a| ≤ w/2)
    {Y : Ω → Bool} (hm : Measurable Y)
    (hlaw : μ.real {t | Y t = true} = labelProbability f L a (searchSteps L w)) :
    μ.real {t | (w*(3/4))/2 < |logZ f - retained w a (Y t)|} ≤ searchConstant / w := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  by_cases h : logZ f - a ≤ -w/4
  · refine (measureReal_mono ?_).trans (hlaw.trans_le (search_low hL hf hw h))
    intro t ht
    by_contra hn
    simp only [mem_ofPred_eq] at ht hn
    rw [retained, ite_eq_right hn] at ht
    exact (not_le.mpr ht) (abs_le.mpr ⟨by linarith, by linarith⟩)
  by_cases h' : w/4 ≤ logZ f - a
  · have hc := measureReal_compl (μ := μ) (measurableSet_eq_fun hm (measurable_const (a := true)))
    rw [hlaw, probReal_univ] at hc
    refine (measureReal_mono ?_).trans (hc.trans_le (search_high_bound hL hξ hf hw hwL h'))
    intro t ht hn
    simp only [mem_ofPred_eq] at ht hn
    rw [retained, ite_eq_left hn] at ht
    exact (not_le.mpr ht) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have he : {t | (w*(3/4))/2 < |logZ f - retained w a (Y t)|} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    simp only [mem_ofPred_eq] at ht
    apply (not_le.mpr ht)
    unfold retained
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  rw [he, measureReal_empty]
  exact div_nonneg (by linarith [searchConstant_ge]) hw.le

end GaussianTilts.Pilot
