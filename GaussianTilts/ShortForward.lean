module

public import GaussianTilts.ShortAssess

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace ShortStep
open Step
open Allocation (Operations Result queryCost)
variable {d m : ℕ} {n r C : ℝ} {f : Space d → ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {η : Measure U} {ν : Measure V}
  {p : Pilot.Randomized d (Space d × Space d) ℝ}
  {D : Local.Code (Space d) (Space d) d U V}
  {M : Space d → Operations (Space d) U V}

abbrev FwdInput (d m : ℕ) (U : Type) := Space d × Space d × Tape d ℝ U m

def fwdBatch (z : FwdInput d m U) :=
  (z.1, Sensor.completed z.2.1 (z.2.2.1,z.2.2.2.1))

theorem fwdBatch_m : Measurable (fwdBatch (d:=d) (m:=m) (U:=U)) :=
  measurable_fst.prodMk (attach_meas.comp
    ((measurable_snd.fst.prodMk measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.fst))

def fwdPacket (a : FwdInput d m U × Values m) : Input d m U :=
  (a.1.1,(a.1.2.1,a.1.2.2.1),a.1.2.2.2.2,a.2)

theorem fwdPacket_m : Measurable (fwdPacket (d:=d) (m:=m) (U:=U)) :=
  measurable_fst.fst.prodMk ((measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.fst).prodMk
    (measurable_fst.snd.snd.snd.snd.prodMk measurable_snd))

def forward (p : Pilot.Randomized d (Space d × Space d) ℝ)
    (D : Local.Code (Space d) (Space d) d U V) (m : ℕ) (n : ℝ) :
    Program (Space d) (FwdInput d m U) ℝ :=
  ((pilots p m).pre _ fwdBatch_m).bind
    (((assess D m n).pre _ fwdPacket_m).post Prod.snd measurable_snd)

variable (H : Pilot.Execution p f r C) (E : Local.Execution D f M η ν)

def fwdReady (m : ℕ) : Set (FwdInput d m U) :=
  {a | fwdBatch a ∈ ready H m ∧ (a.1,a.2.1,a.2.2.2.2) ∈ E.forwardReady}

theorem fwdReady_m (m : ℕ) : MeasurableSet (fwdReady H E m) :=
  ((ready_m H m).preimage fwdBatch_m).inter (E.measurableForwardReady.preimage
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd.snd)))

theorem fwdFull [IsProbabilityMeasure η] (m : ℕ) (x w : Space d) :
    ∀ᵐ t ∂tapeLaw d seedLaw m η, (x,w,t) ∈ fwdReady H E m := by
  have h₁ : MeasurePreserving (fun t : Tape d ℝ U m => (t.1,t.2.1))
      (tapeLaw d seedLaw m η) (seedLaw.prod (restLaw d seedLaw m)) :=
    measurePreserving_fst.comp (measurePreserving_prodAssoc _ _ _).symm
  have h₂ : MeasurePreserving (fun t : Tape d ℝ U m => t.2.2) (tapeLaw d seedLaw m η) η :=
    measurePreserving_snd.comp measurePreserving_snd
  exact (h₁.quasiMeasurePreserving.ae (ready_fill H m x w)).and
    (h₂.quasiMeasurePreserving.ae (E.forwardFull x w))

theorem fwdCharge (x w : Space d) (t : Tape d ℝ U m) :
    optionalWork H M x (Sensor.completed w (t.1,t.2.1)) t.2.2 =
      (Path.sensor H x).triggered (M x) w t := by
  by_cases h : (w,t.1) ∈ (Path.sensor H x).request <;>
    simp [optionalWork,Sensor.completed,Sensor.triggered,h]

theorem forwardRuns (n : ℝ) (x w : Space d) (t : Tape d ℝ U m)
    (h : (x,w,t) ∈ fwdReady H E m) :
    (forward p D m n).RunsLE f (x,w,t) ((Path.sensor H x).forward n (M x).S w t)
      (forwardWork H M x w t) := by
  let a := Sensor.completed w (t.1,t.2.1)
  have h₁ := Program.RunsLE.pre (w := (x,w,t)) fwdBatch_m (runs H x a h.1)
  have h₂ := assess_runs H E n x a t.2.2 h.2
  have h₃ := (Program.RunsLE.pre (w := ((x,w,t),values (Path.sensor H x) a)) fwdPacket_m h₂).post
    measurable_snd
  rw [forwardWork,← fwdCharge]
  exact h₁.bind h₃

include E in
theorem forward_meas (m : ℕ) (n : ℝ) :
    Measurable (fun z : FwdInput d m U =>
      (Path.sensor H z.1).forward n (M z.1).S z.2.1 z.2.2) :=
  (score_meas H E m n).comp (measurable_fst.prodMk
    (join_meas.comp measurable_snd))

end ShortStep
end GaussianTilts
