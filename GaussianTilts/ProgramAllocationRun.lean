module

public import GaussianTilts.ProgramAllocationTrial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

namespace Allocation
open Program

variable {A Z F R : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  [MeasurableSpace F] [MeasurableSpace R] {P : Measure Z} {μ : Measure F} {ν : Measure R}
  {M : Operations Z F R} {D : Routines A Z F R} {f : A → ℝ}

theorem Operations.ReverseLaw.state_dominated [IsProbabilityMeasure μ]
    (hR : M.ReverseLaw P μ ν) :
    QuasiMeasurePreserving M.state (ν.restrict M.ok) P := by
  refine ⟨M.measurableState.aemeasurable,?_⟩
  have he : M.state = Prod.fst ∘ M.exposed := rfl
  rw [he,← Measure.map_map measurable_fst M.measurableExposed,
    show _ = _ from hR,Measure.map_map measurable_fst M.measurablePair]
  exact ((measurePreserving_fst (μ := P) (ν := μ)).quasiMeasurePreserving.mono
    (withDensity_absolutelyContinuous _ M.density) Measure.AbsolutelyContinuous.rfl).absolutelyContinuous

theorem Operations.ReverseLaw.state_ae [IsProbabilityMeasure μ]
    (hR : M.ReverseLaw P μ ν) {B : Z → Prop} (h : ∀ᵐ z ∂P, B z) :
    ∀ᵐ w ∂ν, w ∈ M.ok → B (M.state w) :=
  (ae_restrict_iff' M.measurableOK).mp (hR.state_dominated.ae h)

theorem drawLaw_ae {B : Draw R F → Prop} (k : ℕ)
    (h : ∀ j, ∀ᵐ t ∂ν.prod (iid μ j), B ⟨j,t⟩) :
    ∀ᵐ d ∂drawLaw ν μ k, B d := by
  refine Measure.ae_sum_iff.mpr fun j => Measure.ae_smul_measure ?_ _
  exact (sigma_embedding (fun i => R × (Slot i → F)) j).ae_map_iff.mpr (h j)

namespace Routines
variable [Nonempty A] [IsProbabilityMeasure μ]

/-- Fresh slots are all correct jointly on successful reverse attempts.
The replay check is measurable jointly in the state and fresh tape. -/
theorem Implements.fresh_ae (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (j : ℕ) :
    ∀ᵐ p ∂ν.prod (iid μ j), p.1 ∈ M.ok →
      ∀ i, D.forward.clean.RunsLE f (M.state p.1,p.2 i)
        (M.S (M.state p.1) (p.2 i)) (M.forwardWork (M.state p.1) (p.2 i)) := by
  have he (i : Slot j) : ∀ᵐ p ∂ν.prod (iid μ j), p.1 ∈ M.ok →
      D.forward.CheckedLE f (M.state p.1,p.2 i)
        (M.S (M.state p.1) (p.2 i)) (M.forwardWork (M.state p.1) (p.2 i)) := by
    have hm : Measurable (fun p : R × (Slot j → F) => (M.state p.1,p.2 i)) :=
      (M.measurableState.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    have ho : MeasurableSet {p : R × (Slot j → F) | p.1 ∈ M.ok} :=
      M.measurableOK.preimage measurable_fst
    have hc := D.forward.checkedLE_measurable hf M.measurableS M.measurableForwardWork
    refine (Measure.ae_prod_iff_ae_ae (ho.imp (hc.preimage hm))).mpr ?_
    filter_upwards [hR.state_ae hD.forward] with w hw
    by_cases h : w ∈ M.ok
    · have hi := (measurePreserving_eval (fun _ : Slot j => μ) i).quasiMeasurePreserving.ae
        (hw h)
      exact hi.mono fun _ hh _ => hh.checkedLE
    · exact Eventually.of_forall fun _ hy => (h hy).elim
  filter_upwards [ae_all_iff.mpr he] with p hp
  exact fun hw i => (hp i hw).clean

theorem Implements.level_ae (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (k j : ℕ) :
    ∀ᵐ p ∂ν.prod (iid μ j), ∀ v : ℝ,
      (D.level k j).RunsLE f (p,v) (answer (M.event k) M.output (unpack j (p,v)))
        (M.work (unpack j (p,v))) := by
  have hm : MeasurePreserving Prod.fst (ν.prod (iid μ j)) ν := measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae hD.reverse,
    hm.quasiMeasurePreserving.ae (hR.state_ae hD.target), hD.fresh_ae hf hR j]
    with p hr ht hu
  intro v
  exact level_runs k hr ht hu

theorem Implements.trial_ae (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (k : ℕ) :
    ∀ᵐ t ∂tapeLaw ν μ k, (D.trial k).RunsLE f t
      (answer (M.event k) M.output t) (M.work t) := by
  have hd : ∀ᵐ d ∂drawLaw ν μ k, ∀ v : ℝ, (D.trial k).RunsLE f (d,v)
      (answer (M.event k) M.output (d,v)) (M.work (d,v)) :=
    drawLaw_ae k (fun j => hD.level_ae hf hR k j)
  have hm : MeasurePreserving Prod.fst (tapeLaw ν μ k) (drawLaw ν μ k) :=
    measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae hd] with t ht
  exact ht t.2

theorem Implements.sampler_ae [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ) (r : ℝ) :
    ∀ᵐ t ∂runLaw ν μ r, (D.sampler r).RunsLE f t (M.sample r t) (M.queries r t) := by
  have := tapeLaw_probability ν μ (order_pos r)
  have hp := (hR.event_probability hL (order_pos r)).trans_ne
    (ENNReal.ofReal_ne_zero_iff.mpr (hR.success_pos hL (order_pos r)))
  exact runsLE_repeat_ae (M.event_measurable _) hp (hD.trial_ae hf hR _)

end Routines
end Allocation

end GaussianTilts
