module

public import GaussianTilts.ChainLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Chain
variable {A X Z F R : Type} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}
variable {Y W G T : Type} [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace G] [MeasurableSpace T]
  {Q : Measure W} {μG : Measure G} {νT : Measure T}

theorem add_cost [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {a : Z → ℕ} {c : Z × F → ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : Measurable a) (hc : Measurable c) (hr : 1 ≤ r)
    (h₁ : queryCost P a r ≤ ENNReal.ofReal u)
    (h₂ : ∀ z, queryCost μ (fun t => c (z,t)) r ≤ ENNReal.ofReal v) :
    queryCost (P.prod μ) (fun t => a t.1 + c t) r ≤ ENNReal.ofReal (u+v) := by
  rw [ENNReal.ofReal_add hu hv]
  refine (queryCost_add (P.prod μ) (ha.comp measurable_fst) hc hr).trans ?_
  exact add_le_add ((queryCost_comp measurePreserving_fst ha r).trans_le h₁)
    (conditional_cost hc (by linarith) h₂)

namespace Model
variable [Inhabited Z] [Inhabited W]
  {M : Model X Z F R} {N : Model Y W G T} {b : X × Z → Y} {u v : ℝ}

theorem replay_pair_le (M : Model X Z F R) (N : Model Y W G T)
    (hb : Measurable b) (x : X) (t : (R × F) × (T × G)) :
    (M.seq N b hb).replay x (shuffle t) ≤ M.replay x t.1 +
      N.replay (M.next b x t.1.1) t.2 := by
  obtain ⟨⟨v,a⟩,w,c⟩ := t
  let y := M.next b x v
  have he : (M.seq N b hb).output x (v,w) = pair (M.output x v) (N.output y w) := rfl
  change (M.seq N b hb).replay x ((v,w),a,c) ≤ M.replay x (v,a) + N.replay y (w,c)
  by_cases ht : (M.seq N b hb).output x (v,w) ∈ success
  · rw [replay_ok _ ht,he]
    rw [he] at ht
    have h := (pair_success _ _).mp ht
    rw [pair_fst ht,M.replay_ok h.1,N.replay_ok h.2]
    exact le_rfl
  rw [replay_fail _ ht]
  exact Nat.zero_le _

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure μG]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure νT]

theorem Cost.seq (hM : M.Cost μ ν r u) (hN : N.Cost μG νT r v)
    (hr : 1 ≤ r) (hb : Measurable b) :
    (M.seq N b hb).Cost (μ.prod μG) (ν.prod νT) r (u+v) := by
  refine ⟨add_nonneg hM.nonneg hN.nonneg, ?_, ?_⟩
  · intro x
    let c (t : R × T) := N.reverseWork (M.next b x t.1) t.2
    have hc : Measurable c :=
      N.mw.comp (((M.next_meas hb).comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
    change queryCost (ν.prod νT) (fun t => M.reverseWork x t.1 + c t) r ≤ _
    exact add_cost (P := ν) (μ := νT) (a := M.reverseWork x) (c := c)
      hM.nonneg hN.nonneg (M.reverseWork_meas x) hc hr (hM.rev x)
      (fun w => hN.rev (M.next b x w))
  · intro x
    let c (t : (R × F) × (T × G)) := N.replay (M.next b x t.1.1) t.2
    have hc : Measurable c := N.replay_meas.comp
      (((M.next_meas hb).comp (measurable_const.prodMk measurable_fst.fst)).prodMk measurable_snd)
    have ha := (M.ops x).replayWork_measurable
    have hs := shuffle_law ν μ νT μG
    have hj : Measurable ((M.seq N b hb).replay x) :=
      ((M.seq N b hb).ops x).replayWork_measurable
    rw [← queryCost_comp hs hj r]
    refine (queryCost_mono _ (M.replay_pair_le N hb x) r).trans ?_
    change queryCost ((ν.prod μ).prod (νT.prod μG)) (fun t => M.replay x t.1 + c t) r ≤ _
    exact add_cost (P := ν.prod μ) (μ := νT.prod μG) (a := M.replay x) (c := c)
      hM.nonneg hN.nonneg ha hc hr (hM.fwd x)
      (fun w => hN.fwd (M.next b x w.1))

end Model
end Chain
end GaussianTilts
