module

public import GaussianTilts.BridgeExtendedSquare
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.BridgeExtended

/-! The conditional cost estimate in Appendix H.2 with extended conditional expectations. The random cost may
equal infinity on a set of positive measure. There is no moment assumption
on the work before conditioning, even at order r. -/

open scoped ProbabilityTheory

variable {Ω : Type*} {m₀ mX mW : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  {w Z : Ω → ℝ≥0∞} {F : Ω → ℝ} {r : ℝ}

def cost (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (Z : Ω → ℝ≥0∞) (r : ℝ) :=
  fun z => μ⁻[fun t => Z t ^ r | m] z ^ (1/r)

theorem cost_measurable (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (r : ℝ) : Measurable[m] (cost μ m Z r) :=
  (measurable_condLExp _ _ _).pow_const _

/-- The extended definition agrees with the original real-valued cost
in the integrable case. -/
theorem agrees (m : MeasurableSpace Ω) {V : Ω → ℝ} (hV : 0 ≤ᵐ[μ] V)
    (hr : 0 < r) (hi : Integrable (fun z => V z ^ r) μ) :
    cost μ m (fun z => ENNReal.ofReal (V z)) r =ᵐ[μ]
      fun z => ENNReal.ofReal (condCost μ m V r z) := by
  have hp : 0 ≤ᵐ[μ] (fun z => V z ^ r) :=
    hV.mono fun _ hz => Real.rpow_nonneg hz _
  have h : (fun z => (ENNReal.ofReal (V z)) ^ r) =ᵐ[μ]
      (fun z => ENNReal.ofReal (V z ^ r)) :=
    hV.mono fun _ hz => ENNReal.ofReal_rpow_of_nonneg hz hr.le
  have he := (condLExp_congr_ae (mΩ := m) h).trans (condLExp_ofReal m hi hp)
  filter_upwards [he,condExp_nonneg (m := m) hp] with z hz hz'
  unfold cost condCost
  rw [hz]
  exact ENNReal.ofReal_rpow_of_nonneg hz' (by positivity)

theorem norm_eq (μ ν : Measure[m₀] Ω) (m : MeasurableSpace Ω) (Z : Ω → ℝ≥0∞)
    (hr : 0 < r) :
    eLpNorm (cost μ m Z r) (ENNReal.ofReal (2*r)) ν =
      (∫⁻ z, μ⁻[fun t => Z t ^ r | m] z ^ 2 ∂ν) ^ (1/(2*r)) := by
  have hm : Measurable[m₀] (cost μ m Z r) := (measurable_condLExp' _ _ _).pow_const _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable,ENNReal.toReal_ofReal (by positivity)]
  simp only [cost,eNorm_eq_self,← ENNReal.rpow_mul,
    show 1/r*(2*r) = 2 from by field_simp,ENNReal.rpow_two]

theorem under_density [IsFiniteMeasure μ] (hX : mX ≤ mW) (hW : mW ≤ m₀)
    (hw : Measurable[mX] w) [IsFiniteMeasure (μ.withDensity w)]
    (Z : Ω → ℝ≥0∞) (hr : 0 < r) :
    eLpNorm (cost μ mX Z r) (ENNReal.ofReal (2*r)) (μ.withDensity w) ≤
      eLpNorm (cost μ mW Z r) (ENNReal.ofReal (2*r)) (μ.withDensity w) := by
  rw [norm_eq _ _ _ _ hr,norm_eq _ _ _ _ hr]
  exact ENNReal.rpow_le_rpow (square hX hW hw _) (by positivity)

theorem lemma11 [IsProbabilityMeasure μ]
    (hX : mX ≤ mW) (hW : mW ≤ m₀) (hF : Measurable[mX] F)
    (hI : Integrable (fun z => Real.exp (F z)) μ) (Z : Ω → ℝ≥0∞) (hr : 0 < r) :
    eLpNorm (cost μ mX Z r) (ENNReal.ofReal (2*r)) (μ.tilted F) ≤
      eLpNorm (cost μ mW Z r) (ENNReal.ofReal (2*r)) (μ.tilted F) := by
  have := isProbabilityMeasure_tilted hI
  let w := fun z => ENNReal.ofReal (Real.exp (F z) / ∫ t, Real.exp (F t) ∂μ)
  have hw : Measurable[mX] w := (hF.exp.div_const _).ennreal_ofReal
  have : IsFiniteMeasure (μ.withDensity w) := inferInstanceAs (IsFiniteMeasure (μ.tilted F))
  exact under_density hX hW hw Z hr

/-- Explicit endpoint version. The measurable representative c may take
the value ∞. Work may depend on the entire path and all auxiliary tapes. -/
theorem lemma11_endpoint {d : ℕ} {Ω W : Type*} [MeasurableSpace Ω] [mW : MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → W} {X : Ω → Space d} {f : Space d → ℝ} {r : ℝ}
    (hw : Measurable w) (hX : Measurable[mW.comap w] X) (hmap : μ.map X = gaussian d)
    (hf : Measurable f) (hI : Integrable (fun z => Real.exp (f z)) (gaussian d))
    (Z : Ω → ℝ≥0∞) (hr : 0 < r) :
    ∃ c : Space d → ℝ≥0∞, Measurable c ∧
      cost μ (MeasurableSpace.comap X inferInstance) Z r = c ∘ X ∧
      eLpNorm c (ENNReal.ofReal (2*r)) (target f) ≤
      eLpNorm (cost μ (mW.comap w) Z r) (ENNReal.ofReal (2*r)) (μ.tilted (f ∘ X)) := by
  have hXm : Measurable X := hX.mono hw.comap_le le_rfl
  have hmc := cost_measurable μ (MeasurableSpace.comap X inferInstance) Z r
  obtain ⟨c,hc,he⟩ := hmc.exists_eq_measurable_comp
  refine ⟨c,hc,he,?_⟩
  have hm' : (μ.tilted (f ∘ X)).map X = target f := by rw [push_tilt μ hXm hf,hmap,target]
  rw [← hm', eLpNorm_map_measure hc.aestronglyMeasurable hXm.aemeasurable, ← he]
  have hmF : Measurable[MeasurableSpace.comap X inferInstance] (f ∘ X) :=
    hf.comp (Measurable.of_comap_le le_rfl)
  rw [← hmap] at hI
  exact lemma11 hX.comap_le hw.comap_le hmF (hI.comp_measurable hXm) Z hr

end GaussianTilts.BridgeExtended
