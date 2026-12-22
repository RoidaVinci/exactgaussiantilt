module

public import GaussianTilts.Inputs
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Monotone quantile transport for strictly positive measurable Gaussian tilts.
Dependence on any measurable family of conditioning parameters is measurable. -/

def density (z : ℝ) := ENNReal.ofReal (Real.exp z)

theorem density_pos (z : ℝ) : 0 < density z :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem density_finite (z : ℝ) : density z ≠ ∞ := ENNReal.ofReal_ne_top

theorem density_measurable : Measurable density :=
  measurable_id.exp.ennreal_ofReal

@[simp] theorem density_zero : density 0 = 1 := by simp [density]

theorem density_add (x y : ℝ) : density (x+y) = density x * density y := by
  rw [density, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

theorem density_neg (x : ℝ) : density (-x) = (density x)⁻¹ := by
  rw [density, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  rfl

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {u : E → ℝ}

def reweight (μ : Measure E) (u : E → ℝ) : Measure E := μ.withDensity (density ∘ u)

structure Normalized (μ : Measure E) (u : E → ℝ) : Prop where
  measurable : Measurable u
  mass : (∫⁻ x, density (u x) ∂μ) = 1

theorem Normalized.probability (h : Normalized μ u) : IsProbabilityMeasure (reweight μ u) := by
  constructor
  rw [reweight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h.mass

theorem Normalized.integrable (h : Normalized μ u) :
    Integrable (fun x => Real.exp (u x)) μ := by
  refine ⟨h.measurable.exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change (∫⁻ x, density (u x) ∂μ) < ∞
  rw [h.mass]
  exact ENNReal.one_lt_top

theorem Normalized.ac (h : Normalized μ u) : μ ≪ reweight μ u :=
  withDensity_absolutelyContinuous' (density_measurable.comp h.measurable).aemeasurable
    (Eventually.of_forall fun x => (density_pos (u x)).ne')

theorem reweight_ac (μ : Measure E) (u : E → ℝ) : reweight μ u ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem Normalized.int_eq (h : Normalized μ u) :
    (∫ x, Real.exp (u x) ∂μ) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (Real.exp_pos _).le) h.integrable.aestronglyMeasurable]
  change (∫⁻ x, density (u x) ∂μ).toReal = 1
  rw [h.mass, ENNReal.toReal_one]

theorem reweight_measurable {P : Type*} [MeasurableSpace P] [SFinite μ]
    {U : P → E → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (fun p => reweight μ (U p)) :=
  measurable_withDensity (density_measurable.comp hU)

section Cdf

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem cdf_continuous (hν : ν ≪ volume) : Continuous (cdf ν) := by
  have : NullSingletonClass ν := ⟨fun x => hν (measure_singleton x)⟩
  let F : ℝ → ℝ → ℝ := fun y => (Iic y).indicator 1
  have he : ⇑(cdf ν) = fun y => ∫ x, F y x ∂ν := by
    funext y
    rw [cdf_eq_real]
    exact (integral_indicator_one measurableSet_Iic).symm
  rw [he, continuous_iff_continuousAt]
  intro y
  refine continuousAt_of_dominated (bound := fun _ => (1:ℝ)) (F := F)
    (Eventually.of_forall fun s => (measurable_const.indicator
      (measurableSet_Iic (a := s))).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
      by_cases hx : x ≤ s <;> simp [F,hx]
  · filter_upwards [ν.ae_ne y] with x hx
    rcases lt_or_gt_of_ne hx with hlt|hgt
    · refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [lt_mem_nhds hlt] with z hz
      simp [F, hz.le]
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [gt_mem_nhds hgt] with z hz
      simp [F, not_le.mpr hz]

theorem cdf_strict (hν : volume ≪ ν) : StrictMono (cdf ν) := by
  intro x y hxy
  rw [cdf_eq_real, cdf_eq_real, ← sub_pos, ← measureReal_sdiff
    (Iic_subset_Iic.mpr hxy.le) measurableSet_Iic, Iic_sdiff_Iic]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' ((Real.volume_Ioc).symm.trans (hν hz))

theorem cdf_inside (hν : volume ≪ ν) (x : ℝ) : cdf ν x ∈ Ioo (0:ℝ) 1 := by
  have h := cdf_strict hν
  exact ⟨(cdf_nonneg ν (x-1)).trans_lt (h (by linarith)),
    (h (show x < x+1 by linarith)).trans_le (cdf_le_one _ _)⟩

theorem cdf_surj_open (hν : ν ≪ volume) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ x, cdf ν x = p := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hp.2)).exists
  exact intermediate_value_univ a b (cdf_continuous hν) ⟨ha.le, hb.le⟩

end Cdf

theorem seedLaw_ac : seedLaw ≪ volume :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero

theorem ac_seedLaw : volume ≪ seedLaw :=
  gaussianReal_absolutelyContinuous' 0 one_ne_zero

def quantileMap (v : ℝ → ℝ) (x : ℝ) :=
  Function.invFun (cdf (reweight seedLaw v)) (cdf seedLaw x)

variable {v : ℝ → ℝ}

theorem quantileMap_spec (h : Normalized seedLaw v) (x : ℝ) :
    cdf (reweight seedLaw v) (quantileMap v x) = cdf seedLaw x := by
  have := h.probability
  exact Function.invFun_eq
    (cdf_surj_open ((reweight_ac seedLaw v).trans seedLaw_ac) (cdf_inside ac_seedLaw x))

theorem quantileMap_le_iff (h : Normalized seedLaw v) (x y : ℝ) :
    quantileMap v x ≤ y ↔ cdf seedLaw x ≤ cdf (reweight seedLaw v) y := by
  have := h.probability
  rw [← (cdf_strict (ac_seedLaw.trans h.ac)).le_iff_le, quantileMap_spec h]

theorem quantileMap_strict (h : Normalized seedLaw v) : StrictMono (quantileMap v) := by
  have := h.probability
  intro x y hxy
  rw [← (cdf_strict (ac_seedLaw.trans h.ac)).lt_iff_lt, quantileMap_spec h, quantileMap_spec h]
  exact cdf_strict ac_seedLaw hxy

theorem quantileMap_surj (h : Normalized seedLaw v) : Function.Surjective (quantileMap v) := by
  have := h.probability
  intro y
  obtain ⟨x,hx⟩ := cdf_surj_open seedLaw_ac (cdf_inside (ac_seedLaw.trans h.ac) y)
  exact ⟨x,(cdf_strict (ac_seedLaw.trans h.ac)).injective ((quantileMap_spec h x).trans hx)⟩

theorem quantileMap_push (h : Normalized seedLaw v) :
    seedLaw.map (quantileMap v) = reweight seedLaw v := by
  have := h.probability
  have hmono := quantileMap_strict h
  apply Measure.ext_of_Iic
  intro y
  obtain ⟨x,rfl⟩ := quantileMap_surj h y
  have hs : quantileMap v ⁻¹' Iic (quantileMap v x) = Iic x := by
    ext z
    exact hmono.le_iff_le
  rw [Measure.map_apply hmono.monotone.measurable measurableSet_Iic, hs]
  have hq := quantileMap_spec h x
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def] at hq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hq.symm

theorem quantileMap_joint {P : Type*} [MeasurableSpace P] {U : P → ℝ → ℝ}
    (hU : Measurable (Function.uncurry U)) (h : ∀ p, Normalized seedLaw (U p)) :
    Measurable (fun z : P × ℝ => quantileMap (U z.1) z.2) := by
  apply measurable_of_Iic
  intro y
  have hm : Measurable (fun p => cdf (reweight seedLaw (U p)) y) := by
    have he : (fun p => cdf (reweight seedLaw (U p)) y) =
        fun p => ((reweight seedLaw (U p)) (Iic y)).toReal := by
      funext p
      have := (h p).probability
      exact cdf_eq_real _ _
    rw [he]
    exact ((Measure.measurable_coe measurableSet_Iic).comp
      (reweight_measurable hU)).ennreal_toReal
  have hs : (fun z : P × ℝ => quantileMap (U z.1) z.2) ⁻¹' Iic y =
      {z | cdf seedLaw z.2 ≤ cdf (reweight seedLaw (U z.1)) y} := by
    ext z
    exact quantileMap_le_iff (h z.1) _ _
  rw [hs]
  exact measurableSet_le ((cdf_continuous seedLaw_ac).measurable.comp measurable_snd)
    (hm.comp measurable_fst)

end GaussianTilts.Transport
