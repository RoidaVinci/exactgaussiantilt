module

public import GaussianTilts.RecordLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Allocation

/-! Both reverse work and conditional replays are subadditive on the
independent product. The latter estimate is on the success events, so
it uses no moments above the requested order. -/

variable {Z W F G R S : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace R] [MeasurableSpace S]
  {M : Operations Z F R} {N : Operations W G S}
  {P : Measure Z} {Q : Measure W} {μ : Measure F} {η : Measure G}
  {ν : Measure R} {σ : Measure S}
  {c r : ℝ} {T : Z × W → ℝ}

  [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

namespace Operations

theorem merge_reverse_cost (M : Operations Z F R) (N : Operations W G S)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T) (hr : 1 ≤ r) :
    queryCost (ν.prod σ) (M.merge N c hc T hT hm).reverseWork r ≤
      queryCost ν M.reverseWork r + queryCost σ N.reverseWork r := by
  have hf : MeasurePreserving Prod.fst (ν.prod σ) ν := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (ν.prod σ) σ := measurePreserving_snd
  refine (queryCost_add (ν.prod σ) (M.measurableReverseWork.comp hf.measurable)
    (N.measurableReverseWork.comp hg.measurable) hr).trans_eq ?_
  rw [queryCost_comp hf M.measurableReverseWork, queryCost_comp hg N.measurableReverseWork]

theorem merge_replay_cost (M : Operations Z F R) (N : Operations W G S)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T) (hr : 1 ≤ r) :
    (M.merge N c hc T hT hm).replayCost (ν.prod σ) (μ.prod η) r ≤
      M.replayCost ν μ r + N.replayCost σ η r := by
  let L := M.merge N c hc T hT hm
  have hf : MeasurePreserving (Prod.fst ∘ splitPair) ((ν.prod σ).prod (μ.prod η)) (ν.prod μ) :=
    measurePreserving_fst.comp (splitPair_law ν σ μ η)
  have hg : MeasurePreserving (Prod.snd ∘ splitPair) ((ν.prod σ).prod (μ.prod η)) (σ.prod η) :=
    measurePreserving_snd.comp (splitPair_law ν σ μ η)
  refine (queryCost_mono _ ?_ r).trans ((queryCost_add _
    (M.replayWork_measurable.comp hf.measurable) (N.replayWork_measurable.comp hg.measurable)
      hr).trans_eq ?_)
  · rintro ⟨w,t⟩
    by_cases h : w ∈ L.ok
    · have ha : w.1 ∈ M.ok ∧ w.2 ∈ N.ok := h
      change L.replayWork (w,t) ≤ M.replayWork (w.1,t.1) + N.replayWork (w.2,t.2)
      rw [L.replayWork_ok h,M.replayWork_ok ha.1,N.replayWork_ok ha.2]
      exact le_rfl
    · exact le_trans (L.replayWork_fail h t).le (Nat.zero_le _)
  · rw [queryCost_comp hf M.replayWork_measurable, queryCost_comp hg N.replayWork_measurable]
    rfl

omit [IsProbabilityMeasure ν] in
theorem ReverseLaw.replay_le (hM : M.ReverseLaw P μ ν) (hr : 1 ≤ r) :
    M.replayCost ν μ r ≤ M.weightedForward P μ r := by
  have hp : 0 < r := by linarith
  rw [hM.weighted_exact hp]
  have hk : 1 ≤ ENNReal.ofReal M.K :=
    ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_mono M.kLower)
  exact le_mul_of_one_le_left' (ENNReal.one_le_rpow hk (by positivity))

theorem ReverseLaw.merge_weighted [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hM : M.ReverseLaw P μ ν) (hN : N.ReverseLaw Q η σ)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T) (hr : 1 ≤ r) :
    (M.merge N c hc T hT hm).weightedForward (P.prod Q) (μ.prod η) r ≤
      ENNReal.ofReal (c * (M.K * N.K)) * (M.weightedForward P μ r + N.weightedForward Q η r) := by
  exact ((hM.merge hN hc hT hm).weighted_le hr).trans
    (mul_le_mul_right ((M.merge_replay_cost N hc hT hm hr).trans
      (add_le_add (hM.replay_le hr) (hN.replay_le hr))) _)

end Operations
end GaussianTilts.Allocation
