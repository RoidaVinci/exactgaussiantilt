module

public import GaussianTilts.NormalizerPilot

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Pilot errors on the grid. No moment of the unbounded raw pilot
estimates is needed. -/

open Set

variable {d : ℕ} {U : Sampler d} {f : Space d → ℝ} {B D ξ r : ℝ}

theorem clip_error {b x e v : ℝ} (hb : b ∈ Icc (-e) (1+e))
    (he : 0 ≤ e) (hx : |x-b| ≤ v) :
    |(clip x : ℝ) - b| ≤ v + e := by
  have hv := (abs_nonneg _).trans hx
  obtain ⟨hu,hl⟩ := hb
  obtain ⟨ha,hd⟩ := abs_le.mp hx
  change |min 1 (max 0 x) - b| ≤ _
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,min_eq_right zero_le_one]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [max_eq_right h]
    rcases le_total x 1 with h'|h'
    · rw [min_eq_right h']
      exact hx.trans (le_add_of_nonneg_right he)
    · rw [min_eq_left h']
      exact abs_le.mpr ⟨by linarith,by linarith⟩

def failure (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) (a : Arm) :=
  {t | |estimate U B f k a t - logZ (tempered B f k a)| ≤ accuracy k}ᶜ

def badCell (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) :=
  ⋃ a : Arm, (fun u : Seeds => u a) ⁻¹' failure U B f k a

theorem failure_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) (a : Arm) :
    MeasurableSet (failure U B f k a) :=
  (measurableSet_le (((estimate_measurable U B hf k a).sub_const _).abs) measurable_const).compl

theorem badCell_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) :
    MeasurableSet (badCell U B f k) :=
  MeasurableSet.iUnion fun a => (failure_measurable U B hf k a).preimage (measurable_pi_apply a)

theorem four (u : ℝ) : (∑ _a : Arm, u) = 4*u := by
  simp only [Finset.sum_const,Finset.card_univ,Arm,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num

namespace Assumptions

theorem badCell_prob (h : Assumptions U B ξ r D f) (k : ℕ) :
    seedsLaw.real (badCell U B f k) ≤ 4*accuracy k := by
  unfold badCell
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [← four (accuracy k)]
  refine Finset.sum_le_sum fun a _ => ?_
  have hm : MeasurePreserving (fun u : Seeds => u a) seedsLaw seedLaw :=
    measurePreserving_eval (fun _ : Arm => seedLaw) a
  rw [hm.measureReal_preimage (failure_measurable U B h.observed.1 k a).nullMeasurableSet,
    failure,measureReal_compl (measurableSet_le (((estimate_measurable U B h.observed.1 k a).sub_const _).abs)
      measurable_const),probReal_univ]
  linarith [(h.pilot_spec k a).2.1]

theorem entry_error (h : Assumptions U B ξ r D f) (k : ℕ) (u : Seeds) :
    |(entry U B f k u : ℝ) - difference B f k| ≤
      (4 * accuracy k + 4 * ξ) + (badCell U B f k).indicator 1 u := by
  have he := perturbed_difference h.budget h.nonneg h.observed k
  by_cases hu : u ∈ badCell U B f k
  · rw [indicator_of_mem hu,Pi.one_apply]
    have h1 := (entry U B f k u).property.1
    have h2 := (entry U B f k u).property.2
    obtain ⟨h3,h4⟩ := he
    exact abs_le.mpr ⟨by linarith [accuracy_pos k],by linarith [accuracy_pos k]⟩
  · rw [indicator_of_notMem hu,add_zero]
    unfold entry combine
    refine clip_error he (mul_nonneg (by norm_num) h.nonneg) ?_
    have hs (a : Arm) : |estimate U B f k a (u a) - logZ (tempered B f k a)| ≤ accuracy k := by
      by_contra ha
      exact hu (mem_iUnion.mpr ⟨a,ha⟩)
    have h1 := abs_le.mp (hs (false,false))
    have h2 := abs_le.mp (hs (false,true))
    have h3 := abs_le.mp (hs (true,false))
    have h4 := abs_le.mp (hs (true,true))
    have hd : difference B f k =
        (logZ (tempered B f k (false,false)) + logZ (tempered B f k (false,true))) -
        (logZ (tempered B f k (true,false)) + logZ (tempered B f k (true,true))) := rfl
    rw [hd]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mean_error (h : Assumptions U B ξ r D f) (k : ℕ) :
    |(∫ u, (entry U B f k u : ℝ) ∂seedsLaw) - difference B f k| ≤
      1 / (copies k : ℝ) + 4 * ξ := by
  have hm := entry_measurable U B h.observed.1 k
  have hi : Integrable (fun u => (entry U B f k u : ℝ)) seedsLaw :=
    (integrable_const (1:ℝ)).mono' hm.subtypeVal.aestronglyMeasurable
      (Eventually.of_forall fun u =>
        (Real.norm_of_nonneg (entry U B f k u).property.1).trans_le (entry U B f k u).property.2)
  have hb := badCell_measurable U B h.observed.1 k
  have hI : Integrable ((badCell U B f k).indicator (1:Seeds → ℝ)) seedsLaw :=
    (integrable_const (μ := seedsLaw) (1:ℝ)).indicator hb
  have he := integral_mono (hi.sub (integrable_const (difference B f k))).abs
    ((integrable_const _).add hI) (h.entry_error k)
  have hd := (abs_integral_le_integral_abs (μ := seedsLaw)
    (f := fun u => (entry U B f k u : ℝ) - difference B f k)).trans he
  simp only [Pi.add_apply] at hd
  rw [integral_sub hi (integrable_const _), integral_add (integrable_const _) hI,
    integral_indicator_one hb] at hd
  simp only [integral_const,probReal_univ,one_smul] at hd
  have ha : 8 * accuracy k = 1 / (copies k : ℝ) := by
    have := copies_coe_pos k
    unfold accuracy
    field_simp
  linarith [h.badCell_prob k]

end Assumptions

end GaussianTilts.Normalizer
