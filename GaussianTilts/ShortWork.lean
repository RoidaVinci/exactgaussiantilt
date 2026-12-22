module

public import GaussianTilts.BatchPilot
public import GaussianTilts.StepTriggered
public import GaussianTilts.LocalInterface

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.ShortStep

/-! Work of the short forward and central reverse programs is jointly
measurable in the prefix and all tapes, including the trigger variables. -/

open Step Pilot
open Allocation (queryCost Operations)
open GaussianTilts.Path (sensor)

variable {d m : ℕ} {r C : ℝ} {f : Space d → ℝ}
  {p : Randomized d (Space d × Space d) ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  (H : Execution p f r C)

def pilotWork (x w : Space d) (t : Tape d ℝ U m) :=
  work H x (Sensor.completed w (t.1,t.2.1))

def forwardWork (M : Space d → Operations (Space d) U V)
    (x w : Space d) (t : Tape d ℝ U m) :=
  pilotWork H x w t + (sensor H x).triggered (M x) w t

def centralWork (M : Space d → Operations (Space d) U V)
    (x : Space d) (t : CentralTape d ℝ m U) :=
  work H x t.1.1 + (sensor H x).centralTriggered (M x) t

theorem request_joint_m :
    MeasurableSet {z : Space d × Slot d ℝ | z.2 ∈ (sensor H z.1).request} :=
  measurableSet_le (Path.threshold_m.comp measurable_snd.snd)
    (H.out_m.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))

theorem values_joint_m (m : ℕ) :
    Measurable (fun z : Space d × Batch d ℝ m => values (sensor H z.1) z.2) :=
  Measurable.of_eval fun i => H.out_m.comp (slotInput_m _ i)

theorem selected_joint_m (m : ℕ) :
    Measurable (fun z : Space d × PickTape d ℝ m => (sensor H z.1).selected z.2) :=
  swap_joint (pick_meas.comp (((values_joint_m H m).comp
    (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)) measurable_snd.fst

theorem pilotWork_m :
    Measurable (fun z : Space d × Space d × Tape d ℝ U m => pilotWork H z.1 z.2.1 z.2.2) :=
  (work_m H m).comp (measurable_fst.prodMk (attach_meas.comp
    ((measurable_snd.fst.prodMk measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.fst)))

theorem pilotWork_at (m : ℕ) (x : Space d) :
    Measurable (Function.uncurry (pilotWork H x (m:=m) (U:=U))) :=
  (pilotWork_m H).comp (measurable_const.prodMk measurable_id)

variable {M : Space d → Operations (Space d) U V}
  {D : Local.Code (Space d) (Space d) d U V} {η : Measure U} {ν : Measure V}

theorem forwardWork_m (E : Local.Execution D f M η ν) :
    Measurable (fun z : Space d × Space d × Tape d ℝ U m =>
      forwardWork H M z.1 z.2.1 z.2.2) := by
  have hm := (request_joint_m H).preimage
    (show Measurable (fun z : Space d × Space d × Tape d ℝ U m => (z.1,z.2.1,z.2.2.1)) from
      measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have h := (E.measurableForwardWork.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.snd.snd))).indicator hm
  exact (pilotWork_m H).add h

theorem centralWork_m (E : Local.Execution D f M η ν) :
    Measurable (Function.uncurry (centralWork H M (m:=m))) := by
  have hp : Measurable (fun z : Space d × CentralTape d ℝ m U =>
      (sensor H z.1).selected z.2.1 none) :=
    (measurable_pi_apply none).comp ((selected_joint_m H m).comp
      (measurable_fst.prodMk measurable_snd.fst))
  have hm := (request_joint_m H).preimage (measurable_fst.prodMk hp)
  have h := (E.measurableForwardWork.comp (measurable_fst.prodMk
    (hp.fst.prodMk measurable_snd.snd))).indicator hm
  exact ((work_m H m).comp (measurable_fst.prodMk measurable_snd.fst.fst)).add h

end GaussianTilts.ShortStep
