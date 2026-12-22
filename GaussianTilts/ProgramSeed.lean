module

public import GaussianTilts.ProgramPolicy
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! A single standard Gaussian random variable supplies an arbitrary
standard Borel tape. The decoder depends on the tape distribution only. -/

namespace Program
open Set unitInterval

theorem continuous_seed_cdf : Continuous (cdf seedLaw) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [(monotone_cdf seedLaw).continuousAt_iff_leftLim_eq_rightLim,
    (cdf seedLaw).rightLim_eq]
  refine le_antisymm ((monotone_cdf seedLaw).leftLim_le le_rfl) ?_
  have h := (cdf seedLaw).measure_singleton x
  have ha : seedLaw ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  rw [measure_cdf,ha (measure_singleton x)] at h
  exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm)

theorem strict_seed_cdf : StrictMono (cdf seedLaw) := by
  intro x y hxy
  have h := (cdf seedLaw).measure_Ioc x y
  rw [measure_cdf] at h
  have ha : volume ≪ seedLaw := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  by_contra! hn
  have hzero := ha (h.trans (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hn)))
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hzero
  exact hxy.not_ge (sub_nonpos.mp hzero)

def uniformSeed (t : ℝ) : I := ⟨cdf seedLaw t, cdf_nonneg _ _, cdf_le_one _ _⟩

theorem uniformSeed_measurable : Measurable uniformSeed :=
  continuous_seed_cdf.measurable.subtype_mk

theorem uniformSeed_law : MeasurePreserving uniformSeed seedLaw volume := by
  refine ⟨uniformSeed_measurable, Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply uniformSeed_measurable measurableSet_Iic,unitInterval.volume_Iic]
  by_cases hx : 0 < x.val
  · by_cases hx' : x.val < 1
    · obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot seedLaw).eventually (gt_mem_nhds hx)).exists
      obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop seedLaw).eventually (lt_mem_nhds hx')).exists
      obtain ⟨t,ht⟩ := intermediate_value_univ a b continuous_seed_cdf
        (show x.val ∈ Icc _ _ from ⟨le_of_lt ha,le_of_lt hb⟩)
      have he : uniformSeed ⁻¹' Iic x = Iic t := by
        ext u
        change cdf seedLaw u ≤ x.val ↔ u ≤ t
        rw [← ht,strict_seed_cdf.le_iff_le]
      rw [he,← ofReal_cdf,ht]
    · have he : uniformSeed ⁻¹' Iic x = univ := by
        ext u
        exact iff_true_intro (show cdf seedLaw u ≤ x.val from
          (cdf_le_one _ _).trans (not_lt.mp hx'))
      rw [he,measure_univ,le_antisymm x.property.2 (not_lt.mp hx'),ENNReal.ofReal_one]
  · have he : uniformSeed ⁻¹' Iic x = ∅ := by
      ext u
      have hpos := (cdf_nonneg seedLaw (u-1)).trans_lt
        (strict_seed_cdf (sub_lt_self u zero_lt_one))
      exact iff_of_false (show ¬cdf seedLaw u ≤ x.val from
        (lt_of_le_of_lt (not_lt.mp hx) hpos).not_ge) (notMem_empty _)
    rw [he,measure_empty,ENNReal.ofReal_eq_zero.mpr (not_lt.mp hx)]

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem exists_decode : ∃ g : ℝ → Ω, MeasurePreserving g seedLaw μ := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨f,hf,hμ⟩ := μ.exists_measurable_map_eq
  exact ⟨f ∘ uniformSeed, (show MeasurePreserving f volume μ from ⟨hf,hμ⟩).comp uniformSeed_law⟩

def decode : ℝ → Ω := Classical.choose (exists_decode μ)
theorem decode_law : MeasurePreserving (decode μ) seedLaw μ :=
  Classical.choose_spec (exists_decode μ)
theorem decode_measurable : Measurable (decode μ) := (decode_law μ).measurable

end Program

end GaussianTilts
