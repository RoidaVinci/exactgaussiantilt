module

public import GaussianTilts.ShortRun
public import GaussianTilts.ShortWork
public import GaussianTilts.ChainProgram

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

/-! Common last operation of a forward record and a central reverse trial.
Inputs contain the post-swap distinguished slot, the local tape and the
stored pilot values in their new order. -/

abbrev Input (d m : ℕ) (U : Type) := Space d × Slot d ℝ × U × Values m

def active (d m : ℕ) (U : Type) : Set (Input d m U) :=
  {z | Path.threshold z.2.1.2 ≤ z.2.2.2 none}

theorem active_m : MeasurableSet (active d m U) :=
  measurableSet_le (Path.threshold_m.comp measurable_snd.fst.snd)
    ((measurable_pi_apply none).comp measurable_snd.snd.snd)

def localInput (z : Input d m U) := (z.1,z.2.1.1,z.2.2.1)
theorem localInput_m : Measurable (localInput (d:=d) (m:=m) (U:=U)) :=
  measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)

def addScore (n : ℝ) (z : Input d m U × ℝ) :=
  (z.1.2.1.1,central z.1.2.2.2 + kappa n*z.2)

theorem addScore_m (n : ℝ) : Measurable (addScore (d:=d) (m:=m) (U:=U) n) :=
  measurable_fst.snd.fst.fst.prodMk ((central_meas.comp measurable_fst.snd.snd.snd).add
    (measurable_const.mul measurable_snd))

def noScore (z : Input d m U) := (z.2.1.1,central z.2.2.2)
theorem noScore_m : Measurable (noScore (d:=d) (m:=m) (U:=U)) :=
  measurable_snd.fst.fst.prodMk (central_meas.comp measurable_snd.snd.snd)

def assess (D : Local.Code (Space d) (Space d) d U V) (m : ℕ) (n : ℝ) :
    Program (Space d) (Input d m U) (Space d × ℝ) :=
  Program.branch _ active_m ((D.forward.pre localInput localInput_m).map _ (addScore_m n))
    (Program.pure _ _ noScore_m)

def packet (H : Pilot.Execution p f r C) (x : Space d) (t : Batch d ℝ m) (v : U) :
    Input d m U := (x,t none,v,values (Path.sensor H x) t)

def optionalWork (H : Pilot.Execution p f r C)
    (M : Space d → Operations (Space d) U V) (x : Space d) (t : Batch d ℝ m) (v : U) :=
  (Path.sensor H x).request.indicator (fun z => (M x).forwardWork z.1 v) (t none)

variable (H : Pilot.Execution p f r C) (E : Local.Execution D f M η ν)

omit [MeasurableSpace U] in
theorem packet_active (x : Space d) (t : Batch d ℝ m) (v : U) :
    packet H x t v ∈ active d m U ↔ t none ∈ (Path.sensor H x).request := Iff.rfl

theorem assess_runs (n : ℝ) (x : Space d) (t : Batch d ℝ m) (v : U)
    (hr : (x,(t none).1,v) ∈ E.forwardReady) :
    (assess D m n).RunsLE f (packet H x t v)
      ((t none).1,(Path.sensor H x).score n (M x).S t v) (optionalWork H M x t v) := by
  have hR := central_eq (Path.sensor H x) t
  unfold assess
  by_cases hi : t none ∈ (Path.sensor H x).request
  · apply Chain.branch_yes _ ((packet_active H x t v).mpr hi)
    have hlocal : (D.forward.pre localInput localInput_m).RunsLE f (packet H x t v)
        ((M x).S (t none).1 v) ((M x).forwardWork (t none).1 v) := E.forward _ _ _ hr
    have h := hlocal.map (addScore_m n)
    simp only [addScore,packet,hR] at h
    simpa only [Sensor.score,Sensor.flag,optionalWork,Set.indicator_of_mem hi,mul_one,packet]
      using h
  · apply Chain.branch_no _ (fun h => hi ((packet_active H x t v).mp h))
    have h := (Program.runs_pure (Space d) f noScore_m (packet H x t v)).le
    simp only [noScore,packet,hR] at h
    simpa only [Sensor.score,Sensor.flag,optionalWork,Set.indicator_of_notMem hi,
      mul_zero,zero_mul,add_zero,packet] using h

include E in
theorem score_meas (m : ℕ) (n : ℝ) :
    Measurable (fun z : Space d × Batch d ℝ m × U =>
      (Path.sensor H z.1).score n (M z.1).S z.2.1 z.2.2) := by
  have ht : Measurable (fun z : Space d × Batch d ℝ m × U => z.2.1 none) :=
    (measurable_pi_apply none).comp measurable_snd.fst
  have hf : Measurable (fun z : Space d × Batch d ℝ m × U => (Path.sensor H z.1).flag (z.2.1 none)) := by
    have h := (request_joint_m H).preimage (measurable_fst.prodMk ht)
    have he : (fun z : Space d × Batch d ℝ m × U => (Path.sensor H z.1).flag (z.2.1 none)) =
        {z : Space d × Batch d ℝ m × U | z.2.1 none ∈ (Path.sensor H z.1).request}.indicator
          (fun _ => (1:ℝ)) := by
      funext z
      by_cases h : z.2.1 none ∈ (Path.sensor H z.1).request <;> simp [Sensor.flag,h]
    rw [he]
    exact measurable_const.indicator h
  have hu : Measurable (fun z : Space d × Batch d ℝ m × U => (Path.sensor H z.1).R z.2.1) := by
    simp_rw [← central_eq]
    exact central_meas.comp ((values_joint_m H m).comp (measurable_fst.prodMk measurable_snd.fst))
  exact hu.add ((measurable_const.mul hf).mul
    (E.measurableS.comp (measurable_fst.prodMk (ht.fst.prodMk measurable_snd.snd))))

end ShortStep
end GaussianTilts
