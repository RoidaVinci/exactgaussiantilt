module

public import GaussianTilts.Bridge
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.BridgeExtended

/-! Conditional second moments under an endpoint-measurable density.
All integrals are Lebesgue integrals of nonnegative extended reals. Only
a test function is truncated, never the underlying random variable. -/

variable {Ω : Type*} {m₀ mX mW : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [IsFiniteMeasure μ] {w : Ω → ℝ≥0∞}

/-- The two conditional expectations define exactly the same measure on
the smaller sigma-field, including when work has infinite expectation. -/
theorem equal_trim (hX : mX ≤ mW) (hW : mW ≤ m₀) (Y : Ω → ℝ≥0∞) :
    (μ.withDensity μ⁻[Y|mX]).trim (hX.trans hW) =
      (μ.withDensity μ⁻[Y|mW]).trim (hX.trans hW) := by
  refine @Measure.ext Ω mX _ _ ?_
  intro s hs
  rw [trim_measurableSet_eq _ hs,trim_measurableSet_eq _ hs,
    withDensity_apply _ (hW s (hX s hs)),withDensity_apply _ (hW s (hX s hs)),
    setLIntegral_condLExp (hX.trans hW) _ _ hs,
    setLIntegral_condLExp hW _ _ (hX s hs)]

theorem equal_test (hX : mX ≤ mW) (hW : mW ≤ m₀)
    {a : Ω → ℝ≥0∞} (ha : Measurable[mX] a) (Y : Ω → ℝ≥0∞) :
    (∫⁻ z, μ⁻[Y|mX] z * a z ∂μ) = ∫⁻ z, μ⁻[Y|mW] z * a z ∂μ := by
  have hm := ha.mono (hX.trans hW) le_rfl
  have he := congrArg (fun ν : Measure[mX] Ω => ∫⁻ z, a z ∂ν) (equal_trim (μ:=μ) hX hW Y)
  rw [lintegral_trim _ ha,lintegral_trim _ ha,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_condLExp' _ _ _) hm,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_condLExp' _ _ _) hm] at he
  exact he

theorem equal_weighted (hX : mX ≤ mW) (hW : mW ≤ m₀) (hw : Measurable[mX] w)
    {a : Ω → ℝ≥0∞} (ha : Measurable[mX] a) (Y : Ω → ℝ≥0∞) :
    (∫⁻ z, μ⁻[Y|mX] z * a z ∂μ.withDensity w) =
      ∫⁻ z, μ⁻[Y|mW] z * a z ∂μ.withDensity w := by
  have hm := ha.mono (hX.trans hW) le_rfl
  have hw' := hw.mono (hX.trans hW) le_rfl
  rw [lintegral_withDensity_eq_lintegral_mul μ (g := fun z => μ⁻[Y|mX] z * a z) hw'
      ((measurable_condLExp' mX μ Y).mul hm),
      lintegral_withDensity_eq_lintegral_mul μ (g := fun z => μ⁻[Y|mW] z * a z) hw'
      ((measurable_condLExp' mW μ Y).mul hm)]
  simp only [Pi.mul_apply,mul_left_comm (w _)]
  exact equal_test hX hW (hw.mul ha) Y

theorem young (x y : ℝ≥0∞) : x*y + x*y ≤ x^2 + y^2 := by
  by_cases hx : x = ∞
  · simp [hx]
  by_cases hy : y = ∞
  · simp [hy]
  have hxy := ENNReal.mul_ne_top hx hy
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hxy,hxy⟩)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hx,ENNReal.pow_ne_top hy⟩),
    ENNReal.toReal_add hxy hxy,
    ENNReal.toReal_add (ENNReal.pow_ne_top hx) (ENNReal.pow_ne_top hy),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
  nlinarith [sq_nonneg (x.toReal-y.toReal)]

/-- Test with the endpoint-conditional mean capped at n. The finite
left side can be cancelled, even if the right side is infinite. -/
theorem clip_bound (hX : mX ≤ mW) (hW : mW ≤ m₀) (hw : Measurable[mX] w)
    [IsFiniteMeasure (μ.withDensity w)] (Y : Ω → ℝ≥0∞) (n : ℕ) :
    (∫⁻ z, (μ⁻[Y|mX] z ⊓ (n:ℝ≥0∞))^2 ∂μ.withDensity w) ≤
      ∫⁻ z, μ⁻[Y|mW] z ^ 2 ∂μ.withDensity w := by
  let a := fun z => μ⁻[Y|mX] z ⊓ (n:ℝ≥0∞)
  let ν := μ.withDensity w
  have ha : Measurable[mX] a := (measurable_condLExp _ _ _).inf_const _
  have ha' := ha.mono (hX.trans hW) le_rfl
  have hA : (∫⁻ z, a z ^ 2 ∂ν) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _z, (n:ℝ≥0∞)^2 ∂ν) ?_
      (lintegral_mono fun z => pow_le_pow_left₀ (by positivity) (inf_le_right) 2)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (measure_ne_top _ _)
  have hb : (∫⁻ z, a z ^ 2 ∂ν) ≤ ∫⁻ z, μ⁻[Y|mW] z * a z ∂ν := by
    rw [← equal_weighted hX hW hw ha]
    refine lintegral_mono fun z => ?_
    rw [sq]
    exact mul_le_mul_left inf_le_left _
  apply ENNReal.le_of_add_le_add_left hA
  refine (add_le_add hb hb).trans ?_
  rw [← lintegral_add_left (f := fun z => μ⁻[Y|mW] z * a z) ((measurable_condLExp' _ _ _).mul ha'),
    ← lintegral_add_left (ha'.pow_const (2:ℕ))]
  exact lintegral_mono fun z => (young _ _).trans_eq (add_comm _ _)

theorem square (hX : mX ≤ mW) (hW : mW ≤ m₀) (hw : Measurable[mX] w)
    [IsFiniteMeasure (μ.withDensity w)] (Y : Ω → ℝ≥0∞) :
    (∫⁻ z, μ⁻[Y|mX] z ^ 2 ∂μ.withDensity w) ≤
      ∫⁻ z, μ⁻[Y|mW] z ^ 2 ∂μ.withDensity w := by
  let H := fun (n : ℕ) z => (μ⁻[Y|mX] z ⊓ (n:ℝ≥0∞))^2
  have hm (n : ℕ) : Measurable[m₀] (H n) :=
    ((measurable_condLExp' _ _ _).inf_const _).pow_const _
  have hi : Monotone H := fun _ _ h z =>
    pow_le_pow_left₀ (by positivity) (inf_le_inf_left _ (Nat.cast_le.mpr h)) 2
  have he : (fun z => μ⁻[Y|mX] z ^ 2) = fun z => ⨆ n, H n z := by
    funext z
    unfold H
    rw [← ENNReal.iSup_pow, ← inf_iSup_eq, ENNReal.iSup_natCast,inf_top_eq]
  rw [he,lintegral_iSup hm hi]
  exact iSup_le (clip_bound hX hW hw Y)

end GaussianTilts.BridgeExtended
