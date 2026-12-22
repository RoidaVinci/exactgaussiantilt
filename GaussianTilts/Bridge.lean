module

public import GaussianTilts.Inputs
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-! Conditional costs under an arbitrary change of measure visible at the endpoint. -/
open scoped ProbabilityTheory

section ChangeOfMeasure
variable {Ω : Type*} {m m₀ mW mX : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [IsFiniteMeasure μ] {w : Ω → ℝ≥0∞} {Y : Ω → ℝ}

/-- A change of density measurable in the conditioning sigma-field preserves
the conditional expectation. The density need not be bounded. -/
theorem condExp_preserved (hm : m ≤ m₀) (hw : Measurable[m] w)
    (hwf : ∀ᵐ z ∂μ, w z < ∞) [IsFiniteMeasure (μ.withDensity w)]
    (hy : Integrable Y μ) (hy' : Integrable Y (μ.withDensity w)) :
    μ[Y | m] =ᵐ[μ.withDensity w] (μ.withDensity w)[Y | m] := by
  have hw' : Measurable[m₀] w := hw.mono hm le_rfl
  have hmul : Integrable (Y * (fun z => (w z).toReal)) μ :=
    (integrable_withDensity_iff hw' hwf).mp hy'
  have hpull := condExp_mul_of_stronglyMeasurable_right
    hw.ennreal_toReal.stronglyMeasurable hmul hy
  have hi : Integrable (μ[Y | m]) (μ.withDensity w) :=
    (integrable_withDensity_iff hw' hwf).mpr (integrable_condExp.congr hpull)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hy' (fun _ _ _ => hi.integrableOn)
    ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  have hwfs : ∀ᵐ z ∂μ.restrict s, w z < ∞ := ae_restrict_of_ae hwf
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hw' hwfs _ (hm _ hs),
    setIntegral_withDensity_eq_setIntegral_toReal_smul hw' hwfs _ (hm _ hs)]
  simp only [smul_eq_mul, mul_comm (w _).toReal]
  exact (setIntegral_congr_ae (hm _ hs) (hpull.symm.mono fun z hz _ => hz)).trans
    (setIntegral_condExp hm hmul hs)

/-- Tower and L² contraction. It remains valid when the RHS norm is infinite.
Only the conditional moment needs square integrability for a finite estimate. -/
theorem bridge_square (hX : mX ≤ mW) (hW : mW ≤ m₀)
    (hw : Measurable[mX] w) (hwf : ∀ᵐ z ∂μ, w z < ∞) [IsFiniteMeasure (μ.withDensity w)]
    (Y : Ω → ℝ) :
    eLpNorm (μ[Y | mX]) 2 (μ.withDensity w) ≤
      eLpNorm (μ[Y | mW]) 2 (μ.withDensity w) := by
  have ht := condExp_condExp_of_le (f := Y) (μ := μ) hX hW
  have ht' := (withDensity_absolutelyContinuous μ w).ae_eq ht
  by_cases h : eLpNorm (μ[Y | mW]) 2 (μ.withDensity w) = ∞
  · rw [h]
    exact le_top
  have hm : MemLp (μ[Y | mW]) 2 (μ.withDensity w) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (lt_top_iff_ne_top.mpr h)
  have he := condExp_preserved (hX.trans hW) hw hwf integrable_condExp
    (hm.integrable (by norm_num))
  rw [eLpNorm_congr_ae (ht'.symm.trans he)]
  exact eLpNorm_condExp_le_eLpNorm _ (by norm_num)

end ChangeOfMeasure

section Cost
variable {Ω : Type*} {m₀ mW mX : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [IsProbabilityMeasure μ] {F Z : Ω → ℝ} {r : ℝ}

/-- The root is taken after conditional expectation, before the outer norm. -/
def condCost (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (Z : Ω → ℝ) (r : ℝ) :=
  fun ω => (μ[(fun z => Z z ^ r) | m] ω) ^ (1/r)

omit [IsProbabilityMeasure μ] in
theorem condCost_norm (m : MeasurableSpace Ω) (hZ : 0 ≤ᵐ[μ] Z) (hr : 0 < r)
    {ν : Measure[m₀] Ω} (hν : ν ≪ μ) :
    eLpNorm (condCost μ m Z r) (ENNReal.ofReal (2*r)) ν =
      (eLpNorm (μ[(fun z => Z z ^ r) | m]) 2 ν) ^ (1/r) := by
  let Y := fun z => Z z ^ r
  have hpos : 0 ≤ᵐ[μ] Y := hZ.mono fun _ hz => Real.rpow_nonneg hz _
  have hc := (condExp_nonneg (m := m) hpos).filter_mono hν.ae_le
  have he : condCost μ m Z r =ᵐ[ν] fun z => ‖μ[Y | m] z‖ ^ (1/r) := by
    filter_upwards [hc] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
    rfl
  rw [eLpNorm_congr_ae he, eLpNorm_norm_rpow _ (integrable_condExp.aestronglyMeasurable.mono_ac hν) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), show 2*r*(1/r) = 2 from by field_simp]
  norm_num [Y]

/-- Conditional cost estimate for Appendix H.2. The endpoint and full-path sigma-fields may be any nested pair.
No L^(2r) hypothesis on realized work is used. -/
theorem lemma11 (hX : mX ≤ mW) (hW : mW ≤ m₀) (hF : Measurable[mX] F)
    (hI : Integrable (fun z => Real.exp (F z)) μ)
    (hZ : 0 ≤ᵐ[μ] Z) (hr : 0 < r) (_hZi : Integrable (fun z => Z z ^ r) μ) :
    eLpNorm (condCost μ mX Z r) (ENNReal.ofReal (2*r)) (μ.tilted F) ≤
      eLpNorm (condCost μ mW Z r) (ENNReal.ofReal (2*r)) (μ.tilted F) := by
  have := isProbabilityMeasure_tilted hI
  have hac := tilted_absolutelyContinuous μ F
  rw [condCost_norm mX hZ hr hac, condCost_norm mW hZ hr hac]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  let w := fun z => ENNReal.ofReal (Real.exp (F z) / ∫ t, Real.exp (F t) ∂μ)
  have hw : Measurable[mX] w := (hF.exp.div_const _).ennreal_ofReal
  have : IsFiniteMeasure (μ.withDensity w) := inferInstanceAs (IsFiniteMeasure (μ.tilted F))
  exact bridge_square hX hW hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _

end Cost

/-- Tilts by an observable commute with pushforward. This also handles
rank-deficient Gaussian references and reward tilts of generator outputs. -/
theorem push_tilt {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) {X : Ω → E} {f : E → ℝ} (hX : Measurable X) (hf : Measurable f) :
    (μ.tilted (f ∘ X)).map X = (μ.map X).tilted f := by
  ext s hs
  rw [Measure.map_apply hX hs, Measure.tilted, Measure.tilted, withDensity_apply _ (hX hs),
    withDensity_apply _ hs, integral_map hX.aemeasurable hf.exp.aestronglyMeasurable,
    setLIntegral_map hs ((hf.exp.div_const _).ennreal_ofReal) hX]
  rfl

/-- Explicit endpoint version of the bridge lemma. X can be any measurable
function of W, and all work Z may depend on additional randomness. -/
theorem lemma11_endpoint {d : ℕ} {Ω W : Type*} [MeasurableSpace Ω] [mW : MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → W} {X : Ω → Space d} {Z : Ω → ℝ} {f : Space d → ℝ} {r : ℝ}
    (hw : Measurable w) (hX : Measurable[mW.comap w] X) (hmap : μ.map X = gaussian d)
    (hf : Measurable f) (hI : Integrable (fun z => Real.exp (f z)) (gaussian d))
    (hZ : 0 ≤ᵐ[μ] Z) (hr : 0 < r) (hZi : Integrable (fun z => Z z ^ r) μ) :
    ∃ c : Space d → ℝ, Measurable c ∧
      condCost μ (MeasurableSpace.comap X inferInstance) Z r = c ∘ X ∧
      eLpNorm c (ENNReal.ofReal (2*r)) (target f) ≤
      eLpNorm (condCost μ (mW.comap w) Z r) (ENNReal.ofReal (2*r)) (μ.tilted (f ∘ X)) := by
  have hXm : Measurable X := hX.mono hw.comap_le le_rfl
  have hmc : Measurable[MeasurableSpace.comap X inferInstance]
      (condCost μ (MeasurableSpace.comap X inferInstance) Z r) := by
    unfold condCost
    exact stronglyMeasurable_condExp.measurable.pow_const _
  obtain ⟨c,hc,he⟩ := hmc.exists_eq_measurable_comp
  refine ⟨c,hc,he,?_⟩
  have hm' : (μ.tilted (f ∘ X)).map X = target f := by rw [push_tilt μ hXm hf, hmap, target]
  rw [← hm', eLpNorm_map_measure hc.aestronglyMeasurable hXm.aemeasurable, ← he]
  have hmF : Measurable[MeasurableSpace.comap X inferInstance] (f ∘ X) := hf.comp (Measurable.of_comap_le le_rfl)
  rw [← hmap] at hI
  exact lemma11 hX.comap_le hw.comap_le hmF (hI.comp_measurable hXm) hZ hr hZi

end GaussianTilts
