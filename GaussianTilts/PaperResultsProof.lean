module

public import GaussianTilts.Statements
public import GaussianTilts.PaperMinimax
public import GaussianTilts.Complete

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Paper
open Set

/-- Theorem 1, including the intermediate TV and moment comparisons. -/
theorem theorem1 : Sharp := by
  obtain ⟨hl,hu,hc⟩ := GaussianTilts.theorem1
  refine ⟨?_,?_,?_⟩
  · intro ε he he'
    obtain ⟨c,hc,h⟩ := hl ε he he'
    refine ⟨c,hc,?_⟩
    filter_upwards [h,eventually_ge_atTop 0] with L hL hp
    rw [sampling_eq hp zero_lt_one,mul_assoc]
    exact hL
  · intro r hr
    obtain ⟨C,D,hC,hD,h,H⟩ := hu r hr
    have hp := zero_lt_one.trans_le hr
    refine ⟨C,D,hC,hD,?_,?_⟩
    · filter_upwards [h,eventually_ge_atTop 0] with L hL h'
      rw [sampling_eq h' hp,mul_assoc]
      exact hL
    · intro L hL
      rw [sampling_eq hL hp,mul_assoc,← scale_sq hL]
      exact H L hL
  · intro ε r L he hr hL
    have hp := zero_lt_one.trans_le hr
    rw [sampling_eq hL zero_lt_one,sampling_eq hL hp,sampling_eq hL hp]
    exact hc ε r L he hr

/-- Theorem 5 with the normalized integral as the output specification. -/
theorem theorem2 : Robust := by
  intro r hr
  obtain ⟨c,D,hc,hD,h⟩ := GaussianTilts.theorem2 r hr
  refine ⟨c,D,hc,hD,?_⟩
  intro d B ξ hB hξ ht
  obtain ⟨P,hP⟩ := h d B ξ hB hξ ht
  refine ⟨readProgram P.asProgram,fun f hf => ?_⟩
  have ho := observed_iff.mp hf
  obtain ⟨ht,he,hc⟩ := hP f ho
  refine ⟨integral_exp_pos ho.integrable_exp,readPolicy (zero_lt_one.trans_le hr) ho.1 ht ?_ ?_⟩
  · rw [he]
    exact target_exact ho
  · rw [mul_assoc]
    exact hc

/-- Proposition 6 and the exact-sampling lower constant. -/
theorem proposition3 : CapClaim := by
  constructor
  · intro L h ε hL hh
    rw [sampling_eq hL.le zero_lt_one]
    have he := GaussianTilts.proposition3 hL hh ε
    rw [tail_eq] at he
    exact he
  · refine GaussianTilts.exact_liminf.trans_eq (liminf_congr ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    rw [sampling_eq hL zero_lt_one]
    rfl

/-- Corollary 11 follows from the nonrecursive local construction. -/
theorem corollary6 : UnitClaim := by
  intro r hr
  obtain ⟨c,D,hc,hD,h⟩ := GaussianTilts.corollary6 r hr
  refine ⟨c,D * scale 1,hc,mul_pos hD (scale_pos _),?_⟩
  intro d B ξ hB h₁ hξ ht
  obtain ⟨P,hP⟩ := h d B ξ hB h₁ hξ ht
  refine ⟨readProgram P.asProgram,fun f hf => ?_⟩
  have ho := observed_iff.mp hf
  obtain ⟨ht,he,hc⟩ := hP f ho
  refine ⟨integral_exp_pos ho.integrable_exp,readPolicy (zero_lt_one.trans_le hr) ho.1 ht ?_ ?_⟩
  · rw [he]
    exact target_exact ho
  · exact hc.trans (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left
      (ShortStep.scale_le h₁) hD.le))

/-- Proposition 13 with a single estimator chosen before the observed potential. -/
theorem proposition8 : PilotClaim := by
  intro r hr
  obtain ⟨c,C,hc,hC,h⟩ := GaussianTilts.proposition8 r hr
  refine ⟨c,C,hc,hC,?_⟩
  intro d B ξ τ α hB hξ ht hτ hτ' hα hα'
  obtain ⟨P,hP⟩ := h d B ξ τ α hB hξ ht hτ hτ' hα hα'
  refine ⟨readProgram P.asProgram,fun f hf => ?_⟩
  have ho := observed_iff.mp hf
  obtain ⟨ht,he,hcost⟩ := hP f ho
  refine ⟨integral_exp_pos ho.integrable_exp,readPolicy (zero_lt_one.trans_le hr) ho.1 ht ?_ hcost⟩
  unfold estimate
  have hm : MeasurableSet {x : ℝ | |x - Real.log (Z f)| ≤ τ} :=
    measurableSet_le (measurable_id.sub_const _).abs measurable_const
  rw [measureReal_def,Measure.map_apply (P.out_measurable ho.1) hm]
  exact he

/-- Two-sided estimation complexity for every fixed admissible accuracy and risk. -/
theorem estimation : EstimationClaim := by
  intro τ α hτ ha ha'
  constructor
  · refine (GaussianTilts.estimation_liminf hτ α).trans_eq (liminf_congr ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    rw [estimating_eq hL]
    rfl
  · obtain ⟨c,C,hc,hC,h⟩ := Pilot.estimation_order compiled_unit hτ ha ha'
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [h,eventually_ge_atTop 0] with L he hL
    rw [estimating_eq hL,mul_assoc,mul_assoc C]
    exact he

end Paper
end GaussianTilts
