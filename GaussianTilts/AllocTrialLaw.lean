module

public import GaussianTilts.AllocTape

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

namespace Operations
variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {k : ℕ} (M : Operations Z F R)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem pass_pullback (hk : 0 < k) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in M.event k, f (M.output t) ∂tapeLaw ν μ k) =
    ∫⁻ d, ENNReal.ofReal (M.passRate k d) * f (M.candidate d) ∂drawLaw ν μ k := by
  have hm : Measurable (fun t => f (M.output t)) := hf.comp M.output_measurable
  rw [← lintegral_indicator (M.event_measurable k), tapeLaw,
    lintegral_prod _ (hm.indicator (M.event_measurable k)).aemeasurable]
  apply lintegral_congr
  intro d
  have hi (v : ℝ) : (M.event k).indicator (fun t => f (M.output t)) (d,v) =
      (Set.Ioc 0 (M.passRate k d)).indicator (fun _ => f (M.candidate d)) v := by
    by_cases hv : v ∈ Set.Ioc 0 (M.passRate k d)
    · rw [Set.indicator_of_mem (show (d,v) ∈ M.event k from hv), Set.indicator_of_mem hv]
      rfl
    · rw [Set.indicator_of_notMem (show (d,v) ∉ M.event k from hv), Set.indicator_of_notMem hv]
  simp_rw [hi]
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
    uniform_pass (M.passRate_mem hk d), mul_comm]

omit [IsProbabilityMeasure ν] in
theorem pass_at_level (k j : ℕ) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal (M.passRate k ⟨j,p⟩) * f (M.candidate ⟨j,p⟩)
      ∂ν.prod (iid μ j)) =
    ∫⁻ w in M.ok, M.passMean μ k j (M.exposed w) * f (M.state w) ∂ν := by
  have hm : Measurable fun p => ENNReal.ofReal (M.passRate k ⟨j,p⟩) * f (M.candidate ⟨j,p⟩) :=
    ((M.passRate_measurable k).ennreal_ofReal.mul (hf.comp M.candidate_measurable)).comp
      (draw_mk_measurable j)
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_indicator M.measurableOK]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ M.ok
  · rw [Set.indicator_of_mem hw,passMean]
    have hq : Measurable (fun u => ENNReal.ofReal (M.pass k j (M.exposed w) u)) :=
      (measurable_curry_fixed (M.pass_measurable k j) (M.exposed w)).ennreal_ofReal
    rw [← lintegral_mul_const _ hq]
    apply lintegral_congr
    intro u
    simp only [passRate, candidate, Set.indicator_of_mem hw, exposed]
  · rw [Set.indicator_of_notMem hw]
    simp [passRate,hw]

variable {M}

theorem ReverseLaw.accepted_lintegral (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in M.event k, f (M.output t) ∂tapeLaw ν μ k) =
    ∫⁻ z, ENNReal.ofReal (M.T z / (M.K * W k)) * f z ∂P := by
  rw [M.pass_pullback hk hf]
  have hm : Measurable (fun d => ENNReal.ofReal (M.passRate k d) * f (M.candidate d)) :=
    (M.passRate_measurable k).ennreal_ofReal.mul (hf.comp M.candidate_measurable)
  rw [drawLaw_lintegral hm]
  simp_rw [M.pass_at_level k _ hf]
  exact hR.accepted_sum hL hk hf

/-- Claim 4. Equality of the full subprobability measures including the
success normalization, valid for arbitrary measurable state spaces. -/
theorem ReverseLaw.accepted_map (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) :
    ((tapeLaw ν μ k).restrict (M.event k)).map M.output =
      P.withDensity (fun z => ENNReal.ofReal (M.T z / (M.K * W k))) := by
  ext s hs
  have he := hR.accepted_lintegral hL hk ((measurable_const (a := (1:ℝ≥0∞))).indicator hs)
  rw [withDensity_apply _ hs,Measure.map_apply M.output_measurable hs]
  have he' : (fun t => s.indicator (fun _ => (1:ℝ≥0∞)) (M.output t)) =
      (M.output ⁻¹' s).indicator (fun _ => 1) := by
    ext t
    by_cases ht : M.output t ∈ s
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem (show t ∈ M.output ⁻¹' s from ht)]
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem (show t ∉ M.output ⁻¹' s from ht)]
  have he'' (z : Z) : ENNReal.ofReal (M.T z / (M.K * W k)) * s.indicator (fun _ => 1) z =
      s.indicator (fun y => ENNReal.ofReal (M.T y / (M.K * W k))) z := by
    by_cases hz : z ∈ s <;> simp [hz]
  rw [he',lintegral_indicator (M.output_measurable hs),lintegral_const,one_mul,
    Measure.restrict_apply_univ] at he
  simp_rw [he''] at he
  rwa [lintegral_indicator hs] at he

variable (M)
def normalizer (P : Measure Z) := ∫ z, M.T z ∂P
def targetLaw (P : Measure Z) := P.withDensity (fun z => ENNReal.ofReal (M.T z / M.normalizer P))
def successProb (P : Measure Z) (k : ℕ) := M.normalizer P / (M.K * W k)

omit [IsProbabilityMeasure P] in
theorem targetLaw_eq_tilted (P : Measure Z) :
    M.targetLaw P = P.tilted (fun z => Real.log (M.T z)) := by
  simp only [targetLaw,Measure.tilted,normalizer,Real.exp_log (M.tPos _)]

variable {M}

theorem ReverseLaw.target_integrable (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) : Integrable M.T P := by
  have h := hR.accepted_map hL hk
  have hT := M.tPos
  have hK := M.kPos
  have hW := W_pos hk
  have h' := congrArg (fun κ : Measure Z => κ Set.univ) h
  simp only [Measure.map_apply M.output_measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h'
  have hν := tapeLaw_probability ν μ hk
  have hi : Integrable (fun z => M.T z / (M.K*W k)) P := by
    refine ⟨(M.measurableT.div_const _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun z => M.T z/(M.K*W k))
      (Eventually.of_forall fun z => div_nonneg (hT z).le (by positivity))]
    exact h'.symm.trans_lt (measure_lt_top _ _)
  simpa only [div_mul_cancel₀ _ (mul_pos hK hW).ne'] using hi.mul_const (M.K*W k)

theorem ReverseLaw.normalizer_pos (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) : 0 < M.normalizer P := by
  have he : (fun z => Real.exp (Real.log (M.T z))) = M.T :=
    funext fun z => Real.exp_log (M.tPos z)
  have hi := hR.target_integrable hL hk
  rw [← he] at hi
  exact (integral_exp_pos (f := fun z => Real.log (M.T z)) hi).trans_eq
    (congrArg (fun f => ∫ z, f z ∂P) he)

theorem ReverseLaw.target_probability (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) : IsProbabilityMeasure (M.targetLaw P) := by
  rw [M.targetLaw_eq_tilted]
  apply isProbabilityMeasure_tilted
  simp only [Real.exp_log (M.tPos _)]
  exact hR.target_integrable hL hk

theorem ReverseLaw.success_pos (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) : 0 < M.successProb P k :=
  div_pos (hR.normalizer_pos hL hk) (mul_pos M.kPos (W_pos hk))

theorem ReverseLaw.accepted_scaled (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) :
    ((tapeLaw ν μ k).restrict (M.event k)).map M.output =
      ENNReal.ofReal (M.successProb P k) • M.targetLaw P := by
  rw [hR.accepted_map hL hk,targetLaw,
    ← withDensity_smul _ (M.measurableT.div_const _).ennreal_ofReal]
  apply withDensity_congr_ae
  refine Eventually.of_forall fun z => ?_
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (hR.success_pos hL hk).le]
  have h := hR.normalizer_pos hL hk
  unfold successProb
  field_simp

theorem ReverseLaw.event_probability (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) :
    tapeLaw ν μ k (M.event k) = ENNReal.ofReal (M.successProb P k) := by
  have := hR.target_probability hL hk
  have h := congrArg (fun κ : Measure Z => κ Set.univ) (hR.accepted_scaled hL hk)
  simpa only [Measure.map_apply M.output_measurable MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ,smul_apply,measure_univ,smul_eq_mul,mul_one] using h

end Operations

end GaussianTilts.Allocation
